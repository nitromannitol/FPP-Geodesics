/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Infra.Trajectory
public import AhlbergHoffman.A2.PartE.Infra.SignedDist
public import AhlbergHoffman.A2.PartE.Route.SideRayMeasurable

/-!
# The definitions of the contour-bigeodesic lemma as trajectories of one successor map

For a state `χ` and a sign `σ` the rays `g_n^σ(χ)`, the hit set `Λ_*^σ(χ)` and the line `ℓ_k(χ)` of the last step
of the gap-emptiness theorem are all trajectories of the single successor map `lineSucc D G ξ σ`, the step `v ↦ v + 𝒢_{u_σ(ω)}(ω)(v)`
of the arrow field `𝒢_{u_σ(ω)}(ω)`. This file records the dictionary to the generic trajectory theory of
`Infra/Trajectory.lean` and `Infra/SignedDist.lean`:

* `sideStart D ξ σ n` is the root `x̃_n^σ` of `g_n^σ`; `sideRay_eq_iterate` writes `g_n^σ(k)` as the `k`-th iterate
  of `lineSucc` at it, `range_sideRay_eq_trajSet` the vertex set `V(g_n^σ)` as a `trajSet`, and
  `hitSet_eq_liminfTrajSet` the hit set `Λ_*^σ` as a `liminfTrajSet`;
* `lineVertex_eq_iterate`, `lineSucc_eq_add_lineField`, `lineVertex_eq_line` express the vertices `ℓ_k` and the
  field `lineField` through `lineSucc`;
* `finite_lineSucc_preimage`: every vertex has finitely many `lineSucc`-predecessors (at most four).

It also proves:

* `measurableSet_mem_range_sideRay_route`: `{ξ | v ∈ V(g_n^σ(ξ))}` is Borel;
* `lineSucc_mem_hitSet_segment_route`: `Λ_*^σ` is `lineSucc`-closed and any two of its vertices are joined
  by a `𝒢_{u_σ(ω)}(ω)`-segment inside it;
* `stepDist_lineField_eq_route`: along an injective oriented line, `stepDist` is the difference of the
  indices; `stepDist_lineField_translate` is the translation step of the cocycle identity for `K_U`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section CoreAPI

variable (D : VarData) (G : ContourField)

/-- `x̃_n^σ(χ)`: the root of the ray `g_n^σ`. -/
noncomputable def sideStart (ξ : CrossState D) (σ : Bool) (n : ℤ) : Vertex :=
  if σ then xPlus D ξ n else xMinus D ξ n

theorem sideRay_eq_fieldRay (ξ : CrossState D) (σ : Bool) (n : ℤ) :
    sideRay D G ξ σ n = fieldRay G ξ.ω (sideTime D ξ σ) (sideStart D ξ σ n) := by
  cases σ <;> rfl

theorem lineSucc_eq (ξ : CrossState D) (σ : Bool) (v : Vertex) :
    lineSucc D G ξ σ v = v + unitStep (G ξ.ω (sideTime D ξ σ) v) := by
  unfold lineSucc fieldRay
  rw [arrowPath_succ]; rfl

theorem sideRay_eq_iterate (ξ : CrossState D) (σ : Bool) (n : ℤ) (k : ℕ) :
    sideRay D G ξ σ n k = (lineSucc D G ξ σ)^[k] (sideStart D ξ σ n) := by
  rw [sideRay_eq_fieldRay]
  unfold fieldRay arrowPath
  have : (lineSucc D G ξ σ) = fun y => y + unitStep (G ξ.ω (sideTime D ξ σ) y) := by
    funext y; exact lineSucc_eq D G ξ σ y
  rw [this]

theorem fieldRay_eq_iterate (ξ : CrossState D) (σ : Bool) (x : Vertex) (k : ℕ) :
    fieldRay G ξ.ω (sideTime D ξ σ) x k = (lineSucc D G ξ σ)^[k] x := by
  unfold fieldRay arrowPath
  have : (lineSucc D G ξ σ) = fun y => y + unitStep (G ξ.ω (sideTime D ξ σ) y) := by
    funext y; exact lineSucc_eq D G ξ σ y
  rw [this]

theorem sideRay_succ (ξ : CrossState D) (σ : Bool) (n : ℤ) (k : ℕ) :
    sideRay D G ξ σ n (k + 1) = lineSucc D G ξ σ (sideRay D G ξ σ n k) := by
  rw [sideRay_eq_iterate, sideRay_eq_iterate, Function.iterate_succ_apply']

theorem range_sideRay_eq_trajSet (ξ : CrossState D) (σ : Bool) (n : ℤ) :
    Set.range (sideRay D G ξ σ n) = trajSet (lineSucc D G ξ σ) (sideStart D ξ σ n) := by
  ext v
  simp only [mem_range, trajSet, sideRay_eq_iterate]

theorem hitSet_eq_liminfTrajSet (ξ : CrossState D) (σ : Bool) :
    hitSet D G ξ σ = liminfTrajSet (lineSucc D G ξ σ) (sideStart D ξ σ) := by
  ext v
  rw [mem_hitSet, mem_liminfTrajSet_iff, eventually_atTop]
  simp only [range_sideRay_eq_trajSet]
  constructor
  · rintro ⟨N₀, -, h⟩
    exact ⟨N₀, h⟩
  · rintro ⟨N₀, h⟩
    exact ⟨max N₀ 1, le_max_right _ _, fun N hN => h N ((le_max_left _ _).trans hN)⟩

theorem wPos_zero (σ : Bool) (ξ : CrossState D) : wPos D G σ ξ 0 = y0 D G σ ξ := by
  simp [wPos, crossIter_zero]

theorem lineVertex_eq_iterate (σ : Bool) (ξ : CrossState D) (k : ℕ) :
    lineVertex D G σ ξ k = (lineSucc D G ξ σ)^[k] (y0 D G σ ξ) := by
  unfold lineVertex
  rw [wPos_zero, fieldRay_eq_iterate]

theorem lineSucc_eq_add_lineField (σ : Bool) (ξ : CrossState D) (v : Vertex) :
    lineSucc D G ξ σ v = v + lineField D G σ ξ v := lineSucc_eq D G ξ σ v

theorem finite_lineSucc_preimage (ξ : CrossState D) (σ : Bool) (v : Vertex) :
    {u | lineSucc D G ξ σ u = v}.Finite := by
  have hsub : {u | lineSucc D G ξ σ u = v} ⊆ Set.range (fun i : Fin 4 => v - unitStep i) := by
    intro u hu
    rw [mem_ofPred_eq, lineSucc_eq] at hu
    refine ⟨G ξ.ω (sideTime D ξ σ) u, ?_⟩
    simp only
    rw [← hu]; abel
  exact (Set.finite_range _).subset hsub

/-- The signed step distance along an injective oriented
line `ℓ` (`ℓ (k + 1) = succ_χ (ℓ k)`) is the difference of the indices. -/
theorem stepDist_lineField_eq_route (σ : Bool) (ξ : CrossState D)
    {ℓ : ℤ → Vertex} (hℓ : Function.Injective ℓ) (hs : ∀ k : ℤ, ℓ (k + 1) = lineSucc D G ξ σ (ℓ k))
    (i j : ℤ) :
    stepDist (lineField D G σ ξ) (ℓ i) (ℓ j) = j - i := by
  classical
  have h : stepDist (lineField D G σ ξ) (ℓ i) (ℓ j) =
      signedDist (fun y => y + lineField D G σ ξ y) (ℓ i) (ℓ j) := by
    unfold stepDist signedDist arrowPath
    congr!
  rw [h]
  have h2 : (fun y => y + lineField D G σ ξ y) = lineSucc D G ξ σ := by
    funext y; exact (lineSucc_eq_add_lineField D G σ ξ y).symm
  rw [h2]
  exact signedDist_line hℓ (fun k => (hs k).symm) i j

/-- The translation step of the cocycle identity of `K_U`: a line `ℓ` of `ξ` translated by `-z` is a
line of `ξ'` when the arrows correspond, and the step distances agree. -/
theorem stepDist_lineField_translate (σ : Bool) (ξ ξ' : CrossState D) (z : Vertex)
    {ℓ : ℤ → Vertex} (hℓ : Function.Injective ℓ) (hs : ∀ k : ℤ, ℓ (k + 1) = lineSucc D G ξ σ (ℓ k))
    (hcov : ∀ k : ℤ, lineField D G σ ξ' (ℓ k - z) = lineField D G σ ξ (ℓ k)) (i j : ℤ) :
    stepDist (lineField D G σ ξ') (ℓ i - z) (ℓ j - z) = stepDist (lineField D G σ ξ) (ℓ i) (ℓ j) := by
  have hℓ' : Function.Injective fun k => ℓ k - z := fun a b h => hℓ (sub_left_injective h)
  have hs' : ∀ k : ℤ, (fun k => ℓ k - z) (k + 1) = lineSucc D G ξ' σ ((fun k => ℓ k - z) k) := by
    intro k
    simp only
    rw [lineSucc_eq_add_lineField, hcov k, hs k, lineSucc_eq_add_lineField]
    abel
  have h1 := stepDist_lineField_eq_route D G σ ξ' hℓ' hs' i j
  have h2 := stepDist_lineField_eq_route D G σ ξ hℓ hs i j
  rw [h1, h2]

/-- `ℓ_k(χ) = ℓ(c + k)` for a line `ℓ` through `y₀(χ) = ℓ(c)`. -/
theorem lineVertex_eq_line {ξ : CrossState D} {σ : Bool} {ℓ : ℤ → Vertex}
    (hs : ∀ k : ℤ, ℓ (k + 1) = lineSucc D G ξ σ (ℓ k)) {c : ℤ} (hc : ℓ c = y0 D G σ ξ) (k : ℕ) :
    lineVertex D G σ ξ k = ℓ (c + k) := by
  rw [lineVertex_eq_iterate, ← hc]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← hs]; congr 1; push_cast; ring

/-- The hit set is closed under the successor, and any two of
its vertices are joined by a `𝒢_{u_σ(ω)}(ω)`-segment inside it. -/
theorem lineSucc_mem_hitSet_segment_route (ξ : CrossState D) (σ : Bool) :
    (∀ v ∈ hitSet D G ξ σ, lineSucc D G ξ σ v ∈ hitSet D G ξ σ) ∧
      ∀ v₁ ∈ hitSet D G ξ σ, ∀ v₂ ∈ hitSet D G ξ σ,
        (∃ k : ℕ, fieldRay G ξ.ω (sideTime D ξ σ) v₁ k = v₂ ∧
            ∀ i : ℕ, i ≤ k → fieldRay G ξ.ω (sideTime D ξ σ) v₁ i ∈ hitSet D G ξ σ) ∨
          ∃ k : ℕ, fieldRay G ξ.ω (sideTime D ξ σ) v₂ k = v₁ ∧
            ∀ i : ℕ, i ≤ k → fieldRay G ξ.ω (sideTime D ξ σ) v₂ i ∈ hitSet D G ξ σ := by
  have hsucc : ∀ v ∈ hitSet D G ξ σ, lineSucc D G ξ σ v ∈ hitSet D G ξ σ := by
    intro v hv
    rw [hitSet_eq_liminfTrajSet] at hv ⊢
    filter_upwards [mem_liminfTrajSet_iff.1 hv] with N hN
    obtain ⟨k, rfl⟩ := hN
    exact ⟨k + 1, Function.iterate_succ_apply' _ k _⟩
  have hiter : ∀ v ∈ hitSet D G ξ σ, ∀ i : ℕ, (lineSucc D G ξ σ)^[i] v ∈ hitSet D G ξ σ := by
    intro v hv i
    induction i with
    | zero => exact hv
    | succ i ih => rw [Function.iterate_succ_apply']; exact hsucc _ ih
  refine ⟨hsucc, fun v₁ hv₁ v₂ hv₂ => ?_⟩
  simp only [fieldRay_eq_iterate]
  rw [hitSet_eq_liminfTrajSet] at hv₁ hv₂
  obtain ⟨N, hN₁, hN₂⟩ := ((mem_liminfTrajSet_iff.1 hv₁).and (mem_liminfTrajSet_iff.1 hv₂)).exists
  obtain ⟨a, ha⟩ := hN₁
  obtain ⟨b, hb⟩ := hN₂
  rw [← hitSet_eq_liminfTrajSet] at hv₁ hv₂
  rcases le_total a b with hab | hab
  · left
    refine ⟨b - a, ?_, fun i _ => hiter v₁ hv₁ i⟩
    rw [← hb, ← ha, ← Function.iterate_add_apply, Nat.sub_add_cancel hab]
  · right
    refine ⟨a - b, ?_, fun i _ => hiter v₂ hv₂ i⟩
    rw [← hb, ← ha, ← Function.iterate_add_apply, Nat.sub_add_cancel hab]

end CoreAPI

/-- For every vertex `v`, level `n` and sign `σ`, the set `{χ | v ∈ V(g_n^σ(χ))}` is Borel. It is the countable
union over `k` of the preimages of the point `v` under the Borel maps `χ ↦ g_n^σ(χ)(k)`. -/
theorem measurableSet_mem_range_sideRay_route (P : Measure Config) {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) (σ : Bool) (v : Vertex) (n : ℤ) :
    MeasurableSet {ξ : CrossState D | v ∈ range (sideRay D G ξ σ n)} := by
  have h : {ξ : CrossState D | v ∈ range (sideRay D G ξ σ n)} =
      ⋃ k : ℕ, (fun ξ : CrossState D => sideRay D G ξ σ n k) ⁻¹' {v} := by
    ext ξ
    simp only [mem_ofPred_eq, mem_range, mem_iUnion, mem_preimage, mem_singleton_iff]
  rw [h]
  exact MeasurableSet.iUnion fun k =>
    sideMeas_measurable_sideRay hD hG σ n k (measurableSet_singleton v)

end AhlbergHoffman.A2.PartE
