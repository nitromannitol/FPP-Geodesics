/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord
public import AhlbergHoffman.A2.PartE.Infra.Trajectory

/-!
# The contour rays `g_n^σ` as trajectories of one successor map

For a state `ξ`, a sign `σ` and the domain `h` of `u_σ`, the rays `g_n^σ(ξ)`, the hit set `Λ_*^σ(ξ)` and the
forward rays `γ_{ρ,u_σ}(v; ω)` are trajectories of the single map `markedLineSucc … h`. This file is the
dictionary to the generic trajectory theory of `PartE/Infra/Trajectory.lean`: roots `markedSideStart`, `markedSideRay` as
iterates, `Λ_*^σ` as a `liminfTrajSet`, the first-common-vertex form of trapping as `IsTrapping`, convexity,
segment closure, tails and coalescence of the forward rays, finite fibres of the successor.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
open scoped Classical

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedRecordAux

variable {C : Canon} {J : Chart} {O : OneSided} {D : MarkedVarData} {G : MarkedArrows}

/-- The root `x̃_n^σ` of the ray `g_n^σ`: `x̃_n^-` for `σ = -` and `x̃_n^+` for `σ = +`. -/
noncomputable def markedSideStart (D : MarkedVarData) (σ : Bool) (ξ : MarkedState D) (n : ℤ) : Vertex :=
  match σ with
  | true => markedXPlus D ξ n
  | false => markedXMinus D ξ n

theorem markedSideRay_eq (σ : Bool) (ξ : MarkedState D) (n : ℤ) (h : markedSideDomain C J O D σ ξ) :
    markedSideRay C J O D G σ ξ n h =
      markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedSideStart D σ ξ n) := by
  cases σ <;> rfl

theorem markedRay_eq_iterate (ω : Config) (ρ : Slope) (u : ℝ) (x : Vertex) (k : ℕ) :
    markedRay G ω ρ u x k = (fun y => markedRay G ω ρ u y 1)^[k] x :=
  rfl

theorem markedLineSucc_eq (σ : Bool) (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ) (v : Vertex) :
    markedLineSucc C J O D G σ ξ h v = v + PartE.unitStep (G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v) :=
  rfl

theorem markedRay_eq_iterate_succ (σ : Bool) (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ)
    (x : Vertex) (k : ℕ) :
    markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x k = (markedLineSucc C J O D G σ ξ h)^[k] x :=
  rfl

theorem markedSideRay_eq_iterate (σ : Bool) (ξ : MarkedState D) (n : ℤ) (h : markedSideDomain C J O D σ ξ)
    (k : ℕ) :
    markedSideRay C J O D G σ ξ n h k = (markedLineSucc C J O D G σ ξ h)^[k] (markedSideStart D σ ξ n) := by
  rw [markedSideRay_eq]; rfl

theorem range_markedSideRay_eq_trajSet (σ : Bool) (ξ : MarkedState D) (n : ℤ)
    (h : markedSideDomain C J O D σ ξ) :
    Set.range (markedSideRay C J O D G σ ξ n h) =
      PartE.trajSet (markedLineSucc C J O D G σ ξ h) (markedSideStart D σ ξ n) := by
  ext v
  simp only [mem_range, PartE.trajSet, markedSideRay_eq_iterate]

theorem mem_markedLimInf_iff_liminf (σ : Bool) (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ)
    {v : Vertex} :
    v ∈ markedLimInf C J O D G σ ξ ↔
      v ∈ PartE.liminfTrajSet (markedLineSucc C J O D G σ ξ h) (markedSideStart D σ ξ) := by
  rw [mem_markedLimInf, PartE.mem_liminfTrajSet_iff]
  constructor
  · rintro ⟨h', hv⟩
    filter_upwards [hv] with N hN
    rwa [← range_markedSideRay_eq_trajSet]
  · intro hv
    refine ⟨h, ?_⟩
    filter_upwards [hv] with N hN
    rwa [range_markedSideRay_eq_trajSet]

/-- The parameter `u_σ` lies in `K_ρ(ω) ∩ [0, 𝔏_ρ(ω)]` (`t^±` is a node and `0 < t < 𝔏_ρ(ω)`). -/
theorem markedSideTime_mem (σ : Bool) (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ) :
    markedSideTime C J O D σ ξ h ∈ varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 (D.L ξ.ω ξ.ρ) := by
  have htw := ξ.time_window
  cases σ with
  | true =>
    have hm := tMinus_mem C J O ξ.ω ξ.ρ ξ.t h
    exact ⟨hm.1, hm.2.1, hm.2.2.trans htw.2.le⟩
  | false =>
    have hp := tPlus_mem D C J O ξ.ω ξ.ρ ξ.t h
    exact ⟨hp.1, htw.1.le.trans hp.2.1, hp.2.2⟩

/-- The first-common-vertex form of trapping is `IsTrapping` of the successor at the roots. -/
theorem isTrapping_of_firstCommon (σ : Bool) (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ)
    (hF : ∀ m₁ n m₂ : ℤ, m₁ < n → n < m₂ → ∀ i j : ℕ,
      markedSideRay C J O D G σ ξ m₁ h i = markedSideRay C J O D G σ ξ m₂ h j →
        (∀ i' < i, ∀ j' : ℕ, markedSideRay C J O D G σ ξ m₁ h i' ≠ markedSideRay C J O D G σ ξ m₂ h j') →
          markedSideRay C J O D G σ ξ m₁ h i ∈ Set.range (markedSideRay C J O D G σ ξ n h)) :
    PartE.IsTrapping (markedLineSucc C J O D G σ ξ h) (markedSideStart D σ ξ) := by
  intro m₁ n m₂ h₁ h₂ i hi hfirst
  obtain ⟨j, hj⟩ := hi
  have hij : markedSideRay C J O D G σ ξ m₁ h i = markedSideRay C J O D G σ ξ m₂ h j := by
    rw [markedSideRay_eq_iterate, markedSideRay_eq_iterate]; exact hj.symm
  have hf : ∀ i' < i, ∀ j' : ℕ, markedSideRay C J O D G σ ξ m₁ h i' ≠ markedSideRay C J O D G σ ξ m₂ h j' := by
    intro i' hi' j' hne
    apply hfirst i' hi'
    exact ⟨j', by rw [markedSideRay_eq_iterate, markedSideRay_eq_iterate] at hne; exact hne.symm⟩
  have := hF m₁ n m₂ h₁ h₂ i j hij hf
  rw [range_markedSideRay_eq_trajSet, markedSideRay_eq_iterate] at this
  exact this

/-- Trapping gives convexity of the vertex sets of the rays. -/
theorem mem_range_markedSideRay_of_trapping {σ : Bool} {ξ : MarkedState D}
    {h : markedSideDomain C J O D σ ξ}
    (htrap : PartE.IsTrapping (markedLineSucc C J O D G σ ξ h) (markedSideStart D σ ξ)) {m₁ n m₂ : ℤ}
    (h₁ : m₁ < n) (h₂ : n < m₂) {z : Vertex} (hz₁ : z ∈ Set.range (markedSideRay C J O D G σ ξ m₁ h))
    (hz₂ : z ∈ Set.range (markedSideRay C J O D G σ ξ m₂ h)) :
    z ∈ Set.range (markedSideRay C J O D G σ ξ n h) := by
  rw [range_markedSideRay_eq_trajSet] at hz₁ hz₂ ⊢
  exact PartE.mem_trajSet_of_le_of_le htrap h₁.le h₂.le hz₁ hz₂

/-- Every vertex on `g_{-N}^σ` for infinitely many `N` lies in `Λ_*^σ`, when the successor is trapping. -/
theorem mem_markedLimInf_of_frequently {σ : Bool} {ξ : MarkedState D} {h : markedSideDomain C J O D σ ξ}
    (htrap : PartE.IsTrapping (markedLineSucc C J O D G σ ξ h) (markedSideStart D σ ξ)) {z : Vertex}
    (hz : ∃ᶠ N : ℕ in atTop, z ∈ Set.range (markedSideRay C J O D G σ ξ (-(N : ℤ)) h)) :
    z ∈ markedLimInf C J O D G σ ξ := by
  rw [mem_markedLimInf_iff_liminf σ ξ h, PartE.mem_liminfTrajSet_iff]
  simp only [range_markedSideRay_eq_trajSet] at hz
  obtain ⟨N₁, hN₁⟩ := hz.exists
  exact Filter.eventually_atTop.2 ⟨N₁, PartE.mem_trajSet_of_frequently htrap hN₁ hz⟩

/-- A segment of a trajectory between two points of the liminf set stays in the liminf set. -/
theorem liminfTrajSet_segment {V : Type*} (succ : V → V) (x : ℤ → V) {v₁ v₂ : V}
    (hv₁ : v₁ ∈ PartE.liminfTrajSet succ x) (hv₂ : v₂ ∈ PartE.liminfTrajSet succ x) :
    (∃ k : ℕ, succ^[k] v₁ = v₂ ∧ ∀ i : ℕ, i ≤ k → succ^[i] v₁ ∈ PartE.liminfTrajSet succ x) ∨
      ∃ k : ℕ, succ^[k] v₂ = v₁ ∧ ∀ i : ℕ, i ≤ k → succ^[i] v₂ ∈ PartE.liminfTrajSet succ x := by
  have hiter : ∀ v ∈ PartE.liminfTrajSet succ x, ∀ i : ℕ, succ^[i] v ∈ PartE.liminfTrajSet succ x := by
    intro v hv i
    induction i with
    | zero => exact hv
    | succ i ih => rw [Function.iterate_succ_apply']; exact PartE.succ_mem_liminfTrajSet ih
  obtain ⟨N, hN₁, hN₂⟩ := ((PartE.mem_liminfTrajSet_iff.1 hv₁).and (PartE.mem_liminfTrajSet_iff.1 hv₂)).exists
  obtain ⟨a, ha⟩ := hN₁
  obtain ⟨b, hb⟩ := hN₂
  rcases le_total a b with hab | hab
  · left
    refine ⟨b - a, ?_, fun i _ => hiter v₁ hv₁ i⟩
    rw [← hb, ← ha, ← Function.iterate_add_apply, Nat.sub_add_cancel hab]
  · right
    refine ⟨a - b, ?_, fun i _ => hiter v₂ hv₂ i⟩
    rw [← hb, ← ha, ← Function.iterate_add_apply, Nat.sub_add_cancel hab]

/-- The forward ray from a point of the ray `g_n^σ` is the tail of `g_n^σ`. -/
theorem markedSideRay_add_of_eq (σ : Bool) (ξ : MarkedState D) (n : ℤ) (h : markedSideDomain C J O D σ ξ)
    {k : ℕ} {v : Vertex} (hk : markedSideRay C J O D G σ ξ n h k = v) (j : ℕ) :
    markedSideRay C J O D G σ ξ n h (k + j) =
      markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v j := by
  rw [markedSideRay_eq] at hk ⊢
  rw [← hk, markedRay_add]

/-- The forward ray from a vertex of the hit set is the tail of `g_{-N}^σ` for all large `N`. -/
theorem markedLimInf_tail (σ : Bool) (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ) {v : Vertex}
    (hv : v ∈ markedLimInf C J O D G σ ξ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ k : ℕ, ∀ j : ℕ,
      markedSideRay C J O D G σ ξ (-(N : ℤ)) h (k + j) =
        markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v j := by
  obtain ⟨h', hev⟩ := hv
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨k, hk⟩ := hN₀ N hN
  exact ⟨k, markedSideRay_add_of_eq σ ξ _ h hk⟩

/-- The forward ray from a vertex of the hit set coalesces with every `g_n^σ`, when all the `g_m^σ` coalesce. -/
theorem markedLimInf_coalesce (σ : Bool) (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ)
    (hall : ∀ m n : ℤ, A2.Coalesce (markedSideRay C J O D G σ ξ m h) (markedSideRay C J O D G σ ξ n h))
    {v : Vertex} (hv : v ∈ markedLimInf C J O D G σ ξ) (n : ℤ) :
    A2.Coalesce (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v)
      (markedSideRay C J O D G σ ξ n h) := by
  obtain ⟨N₀, hN⟩ := markedLimInf_tail σ ξ h hv
  obtain ⟨k, hk⟩ := hN N₀ le_rfl
  obtain ⟨i, i', hii⟩ := hall (-(N₀ : ℤ)) n
  refine ⟨i, i' + k, fun a => ?_⟩
  rw [← hk (i + a), show k + (i + a) = i + (k + a) by ring, hii (k + a),
    show i' + (k + a) = i' + k + a by ring]

/-- Every vertex has finitely many predecessors under the successor map. -/
theorem finite_markedLineSucc_preimage (σ : Bool) (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ)
    (v : Vertex) : {u | markedLineSucc C J O D G σ ξ h u = v}.Finite := by
  have hsub : {u | markedLineSucc C J O D G σ ξ h u = v} ⊆
      Set.range (fun i : Fin 4 => v - PartE.unitStep i) := by
    intro u hu
    rw [mem_ofPred_eq, markedLineSucc_eq] at hu
    refine ⟨G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) u, ?_⟩
    simp only
    rw [← hu]; abel
  exact (Set.finite_range _).subset hsub

end MarkedRecordAux

end AhlbergHoffman.A2.PartF
