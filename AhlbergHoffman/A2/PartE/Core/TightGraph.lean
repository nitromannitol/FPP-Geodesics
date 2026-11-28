/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core.Contour
public import AhlbergHoffman.A2.PartE.Core.Excess

/-!
# The interior tight rays `𝓘_u^*(x; ω)` and the first-neighbour rule

Definitions for the first step of the proof of the interior-graph proposition.

The construction: `(F_1, F_2, …)` is the countable Borel covariant collection `𝒜_J^cnt(ω)` of
all-root coalescent ends in `𝒪_J` (`exists_covariant_fusionCollection`, `IsFusionCollection`); for
`u ∈ K(ω) ∩ (0, 𝔏(ω))` and `x ∈ ℤ²`, `𝒯_{<u} = {g_- ∈ 𝒯 ∩ 𝒪_J : V(g_-) < u}` and
`𝒯_{>u} = {g_+ ∈ 𝒯 ∩ 𝒪_J : V(g_+) > u}`; a member `H_-` is *applicable* if `H_- ⪯ g_-` for some `g_- ∈ 𝒯_{<u}`, a member
`H_+` if `g_+ ⪯ H_+` for some `g_+ ∈ 𝒯_{>u}`; and `𝓘_u^*(x; ω)` is the set of `b_u`-tight rays `γ ∈ Tree_x(ω)` with
`H_-(x) ⪯ γ ⪯ H_+(x)` for all applicable `H_-`, `H_+`. The graph `𝒢_u(ω)` assigns to `x` the first neighbour `y` in
`Σ₄ = (e₁, e₂, -e₁, -e₂)` that starts some ray of `𝓘_u^*(x; ω)`.

Conventions. In the construction the order `⪯` is the order of global ends cut immediately clockwise of
`Γ⋆ = end(G_{-a})`. All ends compared here lie in `𝒪_J ∪ {end(G_a)}` (the members `F_i(x)` and the rays `σ n` of the
variation data; a candidate `γ` between an applicable `H_-` and an applicable `H_+` has its end on the arc
`[H_-, H_+] ⊆ 𝒪_J(x)`, so when both exist the two cut orders select the same candidates), and on this arc the cut
order at `G_{-a}` coincides with the cut order at `G_a` (`Γ⋆ ≺ G_a ≺ 𝒪_J ≺ G_b` in the cyclic order); the specification
`IsContourGraph` does not involve `G_{-a}`, so the order is `PartD.EndsLE (Ga ω x)`, the cut at the ray `G_a(x)` from
the root `x` under consideration. The rays of `𝒯 ∩ 𝒪_J` are the rays `D.σ ω n` of the variation data, with
`V(D.σ ω n) = D.τ ω n` (see the parametrization lemma).

* `IsFusionCollection P Ga Gb F` — the specification of the collection `F` given by
  `exists_covariant_fusionCollection`: Borel,
  covariant up to a bijection of the indices, and almost surely (if `𝒪_J ≠ ∅`) all-root ends in `𝒪_J` approximating
  every interior ray in prefixes and Busemann values;
* `LowerApplicable`, `UpperApplicable` — the members `H_-`, `H_+` applicable at `(ω, u)` for the root `x`;
* `tightInterval Ga D F ω u x` — `𝓘_u^*(x; ω)`;
* `tightLevel Ga D F ω u x m` — the level-`m` relaxation of `𝓘_u^*(x; ω)` (tightness of the first `m` edges, the
  order conditions of the first `m + 1` members), used for the compactness argument in the Borel measurability of
  the first-neighbour rule; `LevelReady` — the level `m` is past an applicable pair
  and past its forks with the cut ray (the level sets are closed, and a prefix cylinder of length `m` that meets the
  interval is not the prefix of the cut ray);
* `firstNeighbour S x` — the first `i` in the order of `Σ₄` (`unitStep`) such that some ray of `S` starts with
  `(x, x + e_i)` (`0` if there is none);
* `istarArrow Ga D F` — the arrow field `x ↦ firstNeighbour 𝓘_u^*(x; ω)`, for all `(ω, u)`;
* `istarField Ga D F Ω₀` — the same field, set to `0` unless `ω ∈ Ω₀` and `u ∈ K(ω) ∩ (0, 𝔏(ω))` (the Borel event `Ω₀`
  of probability one on which the pathwise facts of this step hold is chosen by the proof; `IsContourGraph` only asks for
  the behaviour at `u ∈ K(ω) ∩ (0, 𝔏(ω))`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- The specification of the covariant countable collection `(F_i)_{i ∈ ℕ}` used for the interior graph
(see `exists_covariant_fusionCollection`): every `F i x k` is Borel in `ω`; for every `z` there
is a bijection `π` of the indices with `F(θ_z ω) i x = F ω (π i) (x + z) - z` for every `ω`; and almost surely, if
`𝒪_J ≠ ∅`, every `F ω i` is an all-root coalescent end whose representatives all lie in `𝒪_J`, and every interior ray
`h ∈ 𝒪_J(v)` is approximated by the members at the root `v`: for every prefix length `n`, finite set `Fs` and `ε > 0`
some `F ω i v` shares the first `n + 1` vertices of `h` and has `|B(v, z) - B_h(v, z)| < ε` for `z ∈ Fs` (part (ii) of
the fusion proposition). -/
def IsFusionCollection (P : Measure Config) (Ga Gb : Config → Vertex → Ray) (F : Config → ℕ → Vertex → Ray) :
    Prop :=
  (∀ i x k, Measurable fun ω => F ω i x k) ∧
    (∀ z : Vertex, ∃ π : ℕ ≃ ℕ, ∀ ω i x, F (latticeShift z ω) i x = fun k => F ω (π i) (x + z) k - z) ∧
    ∀ᵐ ω ∂P, (∃ x g, Interior Ga Gb ω x g) →
      (∀ i, IsAllRootFamily ω (F ω i) ∧ ∀ x, F ω i x ∈ gapRays Ga Gb ω x) ∧
      ∀ v : Vertex, ∀ h ∈ gapRays Ga Gb ω v, ∀ (n : ℕ) (Fs : Finset Vertex) (ε : ℝ), 0 < ε →
        ∃ i, (∀ k ≤ n, F ω i v k = h k) ∧ ∀ z ∈ Fs, ∀ (hF : F ω i v ∈ rays ω v) (hh : h ∈ rays ω v),
          |rayBusemann ω (F ω i v) v z hF - rayBusemann ω h v z hh| < ε

/-- The member `F_i` is an *applicable lower bound* `H_-` at `(ω, u)` for the root `x`: there is
`g_- ∈ 𝒯_{<u}` (a ray `D.σ ω n` with `V = D.τ ω n < u`) with `F_i(x) ⪯ g_-` in the cut order at `G_a(x)`. -/
def LowerApplicable (Ga : Config → Vertex → Ray) (D : VarData) (F : Config → ℕ → Vertex → Ray) (ω : Config)
    (u : ℝ) (x : Vertex) (i : ℕ) : Prop :=
  ∃ n, D.τ ω n < u ∧ EndsLE (Ga ω x) (F ω i x) (D.σ ω n)

/-- The member `F_i` is an *applicable upper bound* `H_+` at `(ω, u)` for the root `x`: there is
`g_+ ∈ 𝒯_{>u}` (a ray `D.σ ω n` with `V = D.τ ω n > u`) with `g_+ ⪯ F_i(x)`. -/
def UpperApplicable (Ga : Config → Vertex → Ray) (D : VarData) (F : Config → ℕ → Vertex → Ray) (ω : Config)
    (u : ℝ) (x : Vertex) (i : ℕ) : Prop :=
  ∃ n, u < D.τ ω n ∧ EndsLE (Ga ω x) (D.σ ω n) (F ω i x)

/-- `𝓘_u^*(x; ω)`: the `b_u`-tight rays `γ ∈ Tree_x(ω)` (`TightFor ω (b_u) γ`: a geodesic ray with
`b_u(γ_k, γ_{k+1}) = T(γ_k, γ_{k+1})`) from `x` with `H_-(x) ⪯ γ ⪯ H_+(x)` for all applicable `H_-` and `H_+`. -/
def tightInterval (Ga : Config → Vertex → Ray) (D : VarData) (F : Config → ℕ → Vertex → Ray) (ω : Config) (u : ℝ)
    (x : Vertex) : Set Ray :=
  {γ | γ 0 = x ∧ TightFor ω (D.b ω u) γ ∧
    (∀ i, LowerApplicable Ga D F ω u x i → EndsLE (Ga ω x) (F ω i x) γ) ∧
    (∀ i, UpperApplicable Ga D F ω u x i → EndsLE (Ga ω x) γ (F ω i x))}

/-- The level-`m` relaxation of `𝓘_u^*(x; ω)`: the geodesic rays from `x` that are `b_u`-tight on the first `m` edges
and satisfy the order conditions of the members `F_0, …, F_m` only. These sets decrease to `𝓘_u^*(x; ω)`
(`tightInterval = ⋂ m, tightLevel m`), and for `m` past an applicable pair they are closed (a compactness argument for
the Borel measurability of the first-neighbour rule). -/
def tightLevel (Ga : Config → Vertex → Ray) (D : VarData) (F : Config → ℕ → Vertex → Ray) (ω : Config) (u : ℝ)
    (x : Vertex) (m : ℕ) : Set Ray :=
  {γ | γ 0 = x ∧ γ ∈ rays ω x ∧
    (∀ k < m, D.b ω u (γ k) (γ (k + 1)) = (passageTime ω (γ k) (γ (k + 1)) : ℝ)) ∧
    (∀ i ≤ m, LowerApplicable Ga D F ω u x i → EndsLE (Ga ω x) (F ω i x) γ) ∧
    (∀ i ≤ m, UpperApplicable Ga D F ω u x i → EndsLE (Ga ω x) γ (F ω i x))}

/-- The level `m` is *ready* at `(ω, u)` for the root `x`: some applicable lower bound `F_{i₁}` and some applicable
upper bound `F_{i₂}` have indices `≤ m`, and the `m`-step prefix of the cut ray `G_a(x)` differs from those of `F_{i₁}(x)`
and `F_{i₂}(x)`. Readiness is monotone in `m`, and every `m` large enough is ready (the members `F_i(x) ≠ G_a(x)` of
`𝒪_J(x)` have a finite fork with `G_a(x)`). -/
def LevelReady (Ga : Config → Vertex → Ray) (D : VarData) (F : Config → ℕ → Vertex → Ray) (ω : Config) (u : ℝ)
    (x : Vertex) (m : ℕ) : Prop :=
  ∃ i₁ ≤ m, ∃ i₂ ≤ m, LowerApplicable Ga D F ω u x i₁ ∧ UpperApplicable Ga D F ω u x i₂ ∧
    pathPrefix (Ga ω x) m ≠ pathPrefix (F ω i₁ x) m ∧ pathPrefix (Ga ω x) m ≠ pathPrefix (F ω i₂ x) m

open scoped Classical in
/-- The first neighbour `y` in `Σ₄ = (e₁, e₂, -e₁, -e₂)` (`unitStep`) that starts some ray of `S` from
`x`: the least `i : Fin 4` such that some `γ ∈ S` has `γ 1 = x + e_i`; `0` if no `γ ∈ S` has `γ 1 = x + e_i` for some
`i` (for instance `S = ∅`). -/
noncomputable def firstNeighbour (S : Set Ray) (x : Vertex) : Fin 4 :=
  if h : ∃ i : Fin 4, ∃ γ ∈ S, γ 1 = x + unitStep i then
    (Finset.univ.filter fun i : Fin 4 => ∃ γ ∈ S, γ 1 = x + unitStep i).min'
      (by obtain ⟨i, hi⟩ := h; exact ⟨i, by simpa using hi⟩)
  else 0

/-- The arrow field of the interior-graph proposition: `𝒢_u(ω)` assigns to `x` the first neighbour starting some
ray of `𝓘_u^*(x; ω)`. -/
noncomputable def istarArrow (Ga : Config → Vertex → Ray) (D : VarData) (F : Config → ℕ → Vertex → Ray) :
    ContourField :=
  fun ω u x => firstNeighbour (tightInterval Ga D F ω u x) x

open scoped Classical in
/-- The arrow field `istarArrow`, set to `0` unless `ω ∈ Ω₀` and `u ∈ K(ω) ∩ (0, 𝔏(ω))` (the parameters for which
`IsContourGraph` constrains `G`). -/
noncomputable def istarField (Ga : Config → Vertex → Ray) (D : VarData) (F : Config → ℕ → Vertex → Ray)
    (Ω₀ : Set Config) : ContourField :=
  fun ω u x =>
    if ω ∈ Ω₀ ∧ u ∈ D.nodes ω ∩ Ioo 0 (D.L ω) then istarArrow Ga D F ω u x else 0

/-! ### Basic API -/

section API

variable {Ga : Config → Vertex → Ray} {D : VarData} {F : Config → ℕ → Vertex → Ray}

/-- If some ray of `S` starts with `(x, x + e_i)`, the first neighbour is such an `i`. -/
theorem exists_mem_firstNeighbour {S : Set Ray} {x : Vertex} (h : ∃ γ ∈ S, ∃ i : Fin 4, γ 1 = x + unitStep i) :
    ∃ γ ∈ S, γ 1 = x + unitStep (firstNeighbour S x) := by
  classical
  obtain ⟨γ, hγ, i, hi⟩ := h
  have hex : ∃ i : Fin 4, ∃ γ ∈ S, γ 1 = x + unitStep i := ⟨i, γ, hγ, hi⟩
  have hmem := Finset.min'_mem (Finset.univ.filter fun i : Fin 4 => ∃ γ ∈ S, γ 1 = x + unitStep i)
    (by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simpa using hi⟩)
  have hfn : firstNeighbour S x = (Finset.univ.filter fun i : Fin 4 => ∃ γ ∈ S, γ 1 = x + unitStep i).min'
      (by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simpa using hi⟩) := by
    unfold firstNeighbour
    simp only [hex, dite_true]
  rw [hfn]
  simpa using hmem

/-- The level sets decrease to `𝓘_u^*(x; ω)`. -/
theorem tightInterval_eq_iInter_tightLevel (ω : Config) (u : ℝ) (x : Vertex) :
    tightInterval Ga D F ω u x = ⋂ m, tightLevel Ga D F ω u x m := by
  ext γ
  simp only [tightInterval, tightLevel, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, ⟨hr, ht⟩, hlo, hup⟩ m
    refine ⟨h0, h0 ▸ hr, fun k _ => ht k, fun i _ hi => hlo i hi, fun i _ hi => hup i hi⟩
  · intro h
    have h0 : γ 0 = x := (h 0).1
    refine ⟨h0, ⟨h0 ▸ (h 0).2.1, fun k => (h (k + 1)).2.2.1 k (Nat.lt_succ_self k)⟩, fun i hi => ?_,
      fun i hi => ?_⟩
    · exact (h i).2.2.2.1 i le_rfl hi
    · exact (h i).2.2.2.2 i le_rfl hi

theorem tightLevel_antitone (ω : Config) (u : ℝ) (x : Vertex) {m n : ℕ} (hmn : m ≤ n) :
    tightLevel Ga D F ω u x n ⊆ tightLevel Ga D F ω u x m := by
  rintro γ ⟨h0, hr, ht, hlo, hup⟩
  exact ⟨h0, hr, fun k hk => ht k (lt_of_lt_of_le hk hmn), fun i hi => hlo i (hi.trans hmn),
    fun i hi => hup i (hi.trans hmn)⟩

theorem pathPrefix_succ_append (g : Ray) (m : ℕ) :
    pathPrefix g (m + 1) = pathPrefix g m ++ [g (m + 1)] := by
  simp [pathPrefix, List.range_succ]

theorem pathPrefix_eq_of_succ_eq {g h : Ray} {m : ℕ} (e : pathPrefix g (m + 1) = pathPrefix h (m + 1)) :
    pathPrefix g m = pathPrefix h m := by
  rw [pathPrefix_succ_append, pathPrefix_succ_append] at e
  exact List.append_inj_left' e (by simp)

/-- Readiness is monotone in the level. -/
theorem LevelReady.succ {ω : Config} {u : ℝ} {x : Vertex} {m : ℕ} (h : LevelReady Ga D F ω u x m) :
    LevelReady Ga D F ω u x (m + 1) := by
  obtain ⟨i₁, hi₁, i₂, hi₂, hl, hu, h1, h2⟩ := h
  exact ⟨i₁, hi₁.trans (Nat.le_succ m), i₂, hi₂.trans (Nat.le_succ m), hl, hu,
    fun e => h1 (pathPrefix_eq_of_succ_eq e), fun e => h2 (pathPrefix_eq_of_succ_eq e)⟩

/-- Level `0` is never ready (the empty prefixes agree), so a ready level is `≥ 1`. -/
theorem not_levelReady_zero {ω : Config} {u : ℝ} {x : Vertex} : ¬ LevelReady Ga D F ω u x 0 := by
  rintro ⟨i₁, -, i₂, -, -, -, h1, -⟩
  exact h1 (by simp [pathPrefix])

end API

end AhlbergHoffman.A2.PartE
