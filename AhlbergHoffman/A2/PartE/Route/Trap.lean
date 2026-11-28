/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.SidePhase
public import AhlbergHoffman.A2.PartE.Route.TrapWalks
public import AhlbergHoffman.Infra.Planar.Winding
public import AhlbergHoffman.Infra.RayGlue

/-!
# The Jordan trap and the trapping property

Cell form of the crossing-system proposition. For a crossing state
`ξ ∈ Σ_cross`, a sign `σ`, `m₁ < m₂` and `w = g_{m₁}^σ(i) = g_{m₂}^σ(j)` the first common vertex of the rays
`g_{m₁}^σ` and `g_{m₂}^σ`, `S = g_{m₁}^σ[0, i] ∪ g_{m₂}^σ[0, j]` is the vertex set of the two ray segments.

* `exists_trapWinding_route_of_walks`: the winding number `W y = winding (γ.append β) (2 y)` of the closed
  walk `γ.append β` (the orbit walk `γ` from `p_{m₁}` to `p_{m₂}` followed by the closing walk `β`)
  has finite support, is constant across every lattice edge of one phase off `S`, and jumps across each crossed
  edge `ẽ_k`, `m₁ < k < m₂`, with `x̃_k^σ ∉ S`, by the transversal crossing. The vertices of the closed walk are the midpoints `p_k` of
  the crossed edges, the cell centres `c_k`, the doubled ray vertices and the midpoints of ray edges; a parity count
  (`p_k` and ray midpoints have one odd coordinate, `c_k` two, doubled vertices none) and the phases (a ray edge has
  both ends of one phase, a crossed edge ends of two phases) show that the closed walk avoids every doubled vertex
  `2 y`, `y ∉ S`, and every midpoint of an edge of one phase off `S`.
* `exists_finiteTrap_route_of_trapWinding`: `B = {W ≠ 0} ∪ S`.
* `mem_range_sideRay_of_firstCommon_route_of_finiteTrap`: the ray `g_n^σ`, in the phase of `σ`
  (`sideRay_phase_route`), stays in the finite set `B` until it hits `w`, and cannot stay there forever
  because it is injective.

The orbit walk, the closing walk and the transversal crossing are inputs: their
conclusions are the hypotheses `TrapOrbitWalk`, `TrapClosingWalk`, `TrapTransversal` of `exists_trapWinding_route_of_walks`,
`exists_finiteTrap_route_of_walks` and `mem_range_sideRay_of_firstCommon_route_of_walks`, and
`exists_trapWinding_route`, `exists_finiteTrap_route`, `mem_range_sideRay_of_firstCommon_route`
supply them from `Route.TrapWalks`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

theorem trap_mid_eq {u v u' v' : ℤ × ℤ} (h : Planar.squareLattice.Adj u v)
    (h' : Planar.squareLattice.Adj u' v') (he : u + v = u' + v') :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  obtain ⟨a', b'⟩ := u'
  obtain ⟨c', d'⟩ := v'
  rw [Planar.squareLattice_adj_iff] at h h'
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at he h h' ⊢
  omega

theorem trap_adj_sum_parity {u v : ℤ × ℤ} (h : Planar.squareLattice.Adj u v) :
    ((u + v).1 % 2 = 1 ∧ (u + v).2 % 2 = 0) ∨ ((u + v).1 % 2 = 0 ∧ (u + v).2 % 2 = 1) := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  rw [Planar.squareLattice_adj_iff] at h
  simp only [Prod.mk_add_mk] at h ⊢
  omega

theorem trap_two_smul_parity (y : ℤ × ℤ) :
    ((2 : ℤ) • y).1 % 2 = 0 ∧ ((2 : ℤ) • y).2 % 2 = 0 := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  omega

theorem trap_cen_parity (q : ℤ × ℤ) :
    ((2 : ℤ) • q + (1, 1)).1 % 2 = 1 ∧ ((2 : ℤ) • q + (1, 1)).2 % 2 = 1 := by
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  omega

theorem trap_two_smul_inj {y y' : ℤ × ℤ} (h : (2 : ℤ) • y = (2 : ℤ) • y') : y = y' := by
  obtain ⟨a, b⟩ := y
  obtain ⟨c, d⟩ := y'
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h ⊢
  omega

theorem trap_corner_adj (q : ℤ × ℤ) (i : Fin 4) :
    Planar.squareLattice.Adj (corner q i) (corner q (i + 1)) := by
  rw [Planar.squareLattice_adj_iff]
  obtain ⟨a, b⟩ := q
  fin_cases i <;> simp [corner]

theorem trap_xMinus_adj {D : VarData} (ξ : CrossState D) (k : ℤ) :
    Planar.squareLattice.Adj (xMinus D ξ k) (xPlus D ξ k) :=
  trap_corner_adj _ _

/-- `pt n = cen n + step i_n` and `cen (n-1) = cen n + 2 step i_n`. -/
theorem trap_pt_eq {D : VarData} (ξ : CrossState D) (k : ℤ) :
    xMinus D ξ k + xPlus D ξ k = (2 : ℤ) • (crossAt D ξ k).q + (1, 1) + step (crossAt D ξ k).i := by
  unfold xMinus xPlus
  generalize (crossAt D ξ k).i = i
  generalize (crossAt D ξ k).q = q
  obtain ⟨a, b⟩ := q
  fin_cases i <;> simp [corner, step] <;> omega

theorem trap_cen_pred {D : VarData} (ξ : CrossState D) (k : ℤ) :
    (2 : ℤ) • (crossAt D ξ (k - 1)).q + (1, 1) =
      (2 : ℤ) • (crossAt D ξ k).q + (1, 1) + (2 : ℤ) • step (crossAt D ξ k).i := by
  have h : crossAt D ξ (k - 1) = crossingSuccessor D.L D.b (crossAt D ξ k) := by
    rw [← crossAt_neg_one, ← crossAt_add]; congr 1; ring
  rw [h]
  simp only [crossingSuccessor, succData]
  obtain ⟨a, b⟩ := (crossAt D ξ k).q
  generalize step (crossAt D ξ k).i = d
  obtain ⟨c, e⟩ := d
  ext <;> simp <;> omega

section Support

variable {D : VarData} {G : ContourField}

/-- The possible vertices of the closed curve of the Jordan trap. -/
def TrapSupp (D : VarData) (G : ContourField) (ξ : CrossState D) (σ : Bool) (m₁ m₂ : ℤ) (i j : ℕ)
    (z : ℤ × ℤ) : Prop :=
  (∃ k : ℤ, m₁ ≤ k ∧ k ≤ m₂ ∧ z = xMinus D ξ k + xPlus D ξ k) ∨
  (∃ k : ℤ, m₁ ≤ k ∧ k < m₂ ∧ z = (2 : ℤ) • (crossAt D ξ k).q + (1, 1)) ∨
  (∃ l ≤ i, z = (2 : ℤ) • sideRay D G ξ σ m₁ l) ∨ (∃ l ≤ j, z = (2 : ℤ) • sideRay D G ξ σ m₂ l) ∨
  (∃ l < i, z = sideRay D G ξ σ m₁ l + sideRay D G ξ σ m₁ (l + 1)) ∨
  ∃ l < j, z = sideRay D G ξ σ m₂ l + sideRay D G ξ σ m₂ (l + 1)

theorem trap_sideRay_adj (ξ : CrossState D) (σ : Bool) (n : ℤ) (k : ℕ) :
    Planar.squareLattice.Adj (sideRay D G ξ σ n k) (sideRay D G ξ σ n (k + 1)) := by
  rw [← AhlbergHoffman.Glue.grid_eq_squareLattice]
  cases σ
  · exact fieldRay_adj G _ _ _ k
  · exact fieldRay_adj G _ _ _ k

theorem trap_even_mem {ξ : CrossState D} {σ : Bool} {m₁ m₂ : ℤ} {i j : ℕ} {S : Set Vertex}
    (hS : S = sideRay D G ξ σ m₁ '' Iic i ∪ sideRay D G ξ σ m₂ '' Iic j) {z y : ℤ × ℤ}
    (hz : TrapSupp D G ξ σ m₁ m₂ i j z) (hzy : z = (2 : ℤ) • y) : y ∈ S := by
  have h2 := trap_two_smul_parity y
  rcases hz with ⟨k, -, -, hk⟩ | ⟨k, -, -, hk⟩ | ⟨l, hl, hk⟩ | ⟨l, hl, hk⟩ | ⟨l, hl, hk⟩ | ⟨l, hl, hk⟩
  · have h1 := trap_adj_sum_parity (trap_xMinus_adj ξ k)
    rw [← hk, hzy] at h1
    omega
  · have h1 := trap_cen_parity (crossAt D ξ k).q
    rw [← hk, hzy] at h1
    omega
  · rw [hS]
    exact Or.inl ⟨l, hl, (trap_two_smul_inj (hzy.symm.trans hk)).symm⟩
  · rw [hS]
    exact Or.inr ⟨l, hl, (trap_two_smul_inj (hzy.symm.trans hk)).symm⟩
  · have h1 := trap_adj_sum_parity (trap_sideRay_adj (G := G) ξ σ m₁ l)
    rw [← hk, hzy] at h1
    omega
  · have h1 := trap_adj_sum_parity (trap_sideRay_adj (G := G) ξ σ m₂ l)
    rw [← hk, hzy] at h1
    omega

theorem trap_mid_mem {ξ : CrossState D} {σ : Bool} {m₁ m₂ : ℤ} {i j : ℕ} {S : Set Vertex}
    (hS : S = sideRay D G ξ σ m₁ '' Iic i ∪ sideRay D G ξ σ m₂ '' Iic j) {z y y' : ℤ × ℤ}
    (hz : TrapSupp D G ξ σ m₁ m₂ i j z) (hyy' : Planar.squareLattice.Adj y y') (hzy : z = y + y') :
    (y ∈ S ∧ y' ∈ S) ∨ ∃ k : ℤ, (y = xMinus D ξ k ∧ y' = xPlus D ξ k) ∨
      (y = xPlus D ξ k ∧ y' = xMinus D ξ k) := by
  have h2 := trap_adj_sum_parity hyy'
  rcases hz with ⟨k, -, -, hk⟩ | ⟨k, -, -, hk⟩ | ⟨l, hl, hk⟩ | ⟨l, hl, hk⟩ | ⟨l, hl, hk⟩ | ⟨l, hl, hk⟩
  · rcases trap_mid_eq (trap_xMinus_adj ξ k) hyy' (hk.symm.trans hzy) with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact Or.inr ⟨k, Or.inl ⟨h1.symm, h3.symm⟩⟩
    · exact Or.inr ⟨k, Or.inr ⟨h3.symm, h1.symm⟩⟩
  · have h1 := trap_cen_parity (crossAt D ξ k).q
    rw [← hk, hzy] at h1
    omega
  · have h1 := trap_two_smul_parity (sideRay D G ξ σ m₁ l)
    rw [← hk, hzy] at h1
    omega
  · have h1 := trap_two_smul_parity (sideRay D G ξ σ m₂ l)
    rw [← hk, hzy] at h1
    omega
  · rw [hS]
    rcases trap_mid_eq (trap_sideRay_adj (G := G) ξ σ m₁ l) hyy' (hk.symm.trans hzy) with
      ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact Or.inl ⟨Or.inl ⟨l, by simp; omega, h1⟩, Or.inl ⟨l + 1, by simp; omega, h3⟩⟩
    · exact Or.inl ⟨Or.inl ⟨l + 1, by simp; omega, h3⟩, Or.inl ⟨l, by simp; omega, h1⟩⟩
  · rw [hS]
    rcases trap_mid_eq (trap_sideRay_adj (G := G) ξ σ m₂ l) hyy' (hk.symm.trans hzy) with
      ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact Or.inl ⟨Or.inr ⟨l, by simp; omega, h1⟩, Or.inr ⟨l + 1, by simp; omega, h3⟩⟩
    · exact Or.inl ⟨Or.inr ⟨l + 1, by simp; omega, h3⟩, Or.inr ⟨l, by simp; omega, h1⟩⟩

end Support

section Phase

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- The vertex `y` has the phase of the sign `σ` at the level of the state `ξ`: `a_t(y) > s` for `σ = -`
(`false`), `a_t(y) < s` for `σ = +` (`true`). -/
def TrapPh (D : VarData) (ξ : CrossState D) (σ : Bool) (y : Vertex) : Prop :=
  if σ then Profile D.b ξ.ω ξ.t y < ξ.s else ξ.s < Profile D.b ξ.ω ξ.t y

theorem trapPh_true {ξ : CrossState D} {y : Vertex} :
    TrapPh D ξ true y ↔ Profile D.b ξ.ω ξ.t y < ξ.s := by simp [TrapPh]

theorem trapPh_false {ξ : CrossState D} {y : Vertex} :
    TrapPh D ξ false y ↔ ξ.s < Profile D.b ξ.ω ξ.t y := by simp [TrapPh]

theorem trapPh_not_both {ξ : CrossState D} {σ : Bool} {y : Vertex} :
    ¬ (TrapPh D ξ σ y ∧ TrapPh D ξ (!σ) y) := by
  cases σ <;> simp only [Bool.not_true, Bool.not_false, trapPh_true, trapPh_false] <;>
    intro h <;> linarith [h.1, h.2]

theorem trapPh_xMinus (ξ : CrossState D) (n : ℤ) : TrapPh D ξ false (xMinus D ξ n) :=
  trapPh_false.2 (profile_xPlus_lt_lt_xMinus ξ n).2

theorem trapPh_xPlus (ξ : CrossState D) (n : ℤ) : TrapPh D ξ true (xPlus D ξ n) :=
  trapPh_true.2 (profile_xPlus_lt_lt_xMinus ξ n).1

theorem trapPh_fieldRay (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (σ : Bool) {x : Vertex} (hx : TrapPh D ξ σ x) (k : ℕ) :
    TrapPh D ξ σ (fieldRay G ξ.ω (sideTime D ξ σ) x k) := by
  cases σ
  · exact trapPh_false.2 ((sideRay_phase_route hΩ hξ.2.1 hξ.2.2 ξ.s x).1 (trapPh_false.1 hx) k)
  · exact trapPh_true.2 ((sideRay_phase_route hΩ hξ.2.1 hξ.2.2 ξ.s x).2 (trapPh_true.1 hx) k)

theorem trap_sideRay_eq_fieldRay (ξ : CrossState D) (σ : Bool) (n : ℤ) (k : ℕ) :
    sideRay D G ξ σ n k = fieldRay G ξ.ω (sideTime D ξ σ) (sideRay D G ξ σ n 0) k := by
  cases σ <;> rfl

theorem trapPh_sideRay (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (σ : Bool) (n : ℤ) (k : ℕ) : TrapPh D ξ σ (sideRay D G ξ σ n k) := by
  rw [trap_sideRay_eq_fieldRay]
  refine trapPh_fieldRay hΩ hξ σ ?_ k
  cases σ
  · exact trapPh_xMinus ξ n
  · exact trapPh_xPlus ξ n

theorem trap_lineSucc_sideRay (ξ : CrossState D) (σ : Bool) (n : ℤ) (k : ℕ) :
    lineSucc D G ξ σ (sideRay D G ξ σ n k) = sideRay D G ξ σ n (k + 1) := by
  rw [trap_sideRay_eq_fieldRay (G := G) ξ σ n k, trap_sideRay_eq_fieldRay (G := G) ξ σ n (k + 1)]
  unfold lineSucc
  rw [fieldRay_add]

end Phase

section Winding

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- The conclusion of the orbit walk lemma (`exists_orbitWalk_route`) for the data. -/
abbrev TrapOrbitWalk (D : VarData) (ξ : CrossState D) (m₁ m₂ : ℤ) : Prop :=
  ∀ pt cen : ℤ → ℤ × ℤ, (∀ k, pt k = xMinus D ξ k + xPlus D ξ k) →
    (∀ k, cen k = (2 : ℤ) • (crossAt D ξ k).q + (1, 1)) →
    ∃ γ : Planar.squareLattice.Walk (pt m₁) (pt m₂), γ.IsTrail ∧
      (∀ z ∈ γ.support,
        (∃ k, m₁ ≤ k ∧ k ≤ m₂ ∧ z = pt k) ∨ ∃ k, m₁ ≤ k ∧ k < m₂ ∧ z = cen k) ∧
      ∀ k, m₁ ≤ k → k ≤ m₂ →
        (γ.darts.map (·.toProd)).filter (fun e => e.1 = pt k ∨ e.2 = pt k) =
          (if k = m₁ then [] else [(cen (k - 1), pt k)]) ++
            (if k = m₂ then [] else [(pt k, cen k)])

/-- The conclusion of the closing walk lemma (`exists_closingWalk_route`) for the data. -/
abbrev TrapClosingWalk (D : VarData) (G : ContourField) (ξ : CrossState D) (σ : Bool) (m₁ m₂ : ℤ)
    (i j : ℕ) : Prop :=
  ∀ pt : ℤ → ℤ × ℤ, (∀ k, pt k = xMinus D ξ k + xPlus D ξ k) →
    ∃ β : Planar.squareLattice.Walk (pt m₂) (pt m₁), β.IsTrail ∧
      (∀ z ∈ β.support, z = pt m₁ ∨ z = pt m₂ ∨
        (∃ l ≤ i, z = (2 : ℤ) • sideRay D G ξ σ m₁ l) ∨
        (∃ l ≤ j, z = (2 : ℤ) • sideRay D G ξ σ m₂ l) ∨
        (∃ l < i, z = sideRay D G ξ σ m₁ l + sideRay D G ξ σ m₁ (l + 1)) ∨
        ∃ l < j, z = sideRay D G ξ σ m₂ l + sideRay D G ξ σ m₂ (l + 1)) ∧
      (β.darts.map (·.toProd)).filter (fun e => e.1 = pt m₂ ∨ e.2 = pt m₂) =
        [(pt m₂, (2 : ℤ) • sideRay D G ξ σ m₂ 0)] ∧
      (β.darts.map (·.toProd)).filter (fun e => e.1 = pt m₁ ∨ e.2 = pt m₁) =
        [((2 : ℤ) • sideRay D G ξ σ m₁ 0, pt m₁)]

/-- The conclusion of the transversal crossing lemma (`winding_ne_of_transversal_route`). -/
abbrev TrapTransversal : Prop :=
  ∀ {p : ℤ × ℤ} (c : Planar.squareLattice.Walk p p) {y y' d : ℤ × ℤ},
    Planar.squareLattice.Adj y y' → Planar.squareLattice.Adj 0 d →
    (y'.1 - y.1) * d.1 + (y'.2 - y.2) * d.2 = 0 →
    (2 : ℤ) • y ∉ c.support → (2 : ℤ) • y' ∉ c.support →
    ((c.darts.map (·.toProd)).filter (fun e => e.1 = y + y' ∨ e.2 = y + y') =
        [(y + y' + d, y + y'), (y + y', y + y' - d)] ∨
      (c.darts.map (·.toProd)).filter (fun e => e.1 = y + y' ∨ e.2 = y + y') =
        [(y + y', y + y' - d), (y + y' + d, y + y')]) →
    Planar.winding c ((2 : ℤ) • y) ≠ Planar.winding c ((2 : ℤ) • y')

theorem trap_adj_double {y y' : ℤ × ℤ} (h : Planar.squareLattice.Adj y y') :
    Planar.squareLattice.Adj ((2 : ℤ) • y) (y + y') ∧ Planar.squareLattice.Adj (y + y') ((2 : ℤ) • y') := by
  obtain ⟨a, b⟩ := y
  obtain ⟨c, d⟩ := y'
  rw [Planar.squareLattice_adj_iff] at h
  simp only [Planar.squareLattice_adj_iff, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  omega

theorem trap_adj_step (i : Fin 4) : Planar.squareLattice.Adj 0 (step i) := by
  rw [Planar.squareLattice_adj_iff]
  fin_cases i <;> simp [step]

theorem trap_perp (q : ℤ × ℤ) (i : Fin 4) :
    ((corner q (i + 1)).1 - (corner q i).1) * (step i).1 +
      ((corner q (i + 1)).2 - (corner q i).2) * (step i).2 = 0 := by
  obtain ⟨a, b⟩ := q
  fin_cases i <;> simp [corner, step]

theorem trapPh_eq {ξ : CrossState D} {σ σ' : Bool} {y : Vertex} (h : TrapPh D ξ σ y)
    (h' : TrapPh D ξ σ' y) : σ = σ' := by
  cases σ <;> cases σ' <;> first | rfl | (exfalso; simp only [trapPh_true, trapPh_false] at h h'; linarith)

theorem trap_xMinus_xPlus_not (ξ : CrossState D) (σ : Bool) (k : ℤ) :
    ¬ (TrapPh D ξ σ (xMinus D ξ k) ∧ TrapPh D ξ σ (xPlus D ξ k)) := fun h =>
  absurd (trapPh_eq h.1 (trapPh_xMinus ξ k)) (by
    rintro rfl
    exact absurd (trapPh_eq h.2 (trapPh_xPlus ξ k)) (by simp))

theorem exists_trapWinding_route_of_walks (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (σ : Bool) {m₁ m₂ : ℤ} (hm : m₁ < m₂) {i j : ℕ}
    (hij : sideRay D G ξ σ m₁ i = sideRay D G ξ σ m₂ j)
    (hfirst : ∀ i' < i, ∀ j' : ℕ, sideRay D G ξ σ m₁ i' ≠ sideRay D G ξ σ m₂ j')
    (S : Set Vertex) (hS : S = sideRay D G ξ σ m₁ '' Iic i ∪ sideRay D G ξ σ m₂ '' Iic j)
    (hγ : TrapOrbitWalk D ξ m₁ m₂) (hβ : TrapClosingWalk D G ξ σ m₁ m₂ i j) (hT : TrapTransversal) :
    ∃ W : Vertex → ℤ, (∃ R : ℤ, ∀ y : Vertex, R ≤ max |y.1| |y.2| → W y = 0) ∧
      (∀ y y' : Vertex, Planar.squareLattice.Adj y y' → y ∉ S → y' ∉ S →
        ((ξ.s < Profile D.b ξ.ω ξ.t y ∧ ξ.s < Profile D.b ξ.ω ξ.t y') ∨
          (Profile D.b ξ.ω ξ.t y < ξ.s ∧ Profile D.b ξ.ω ξ.t y' < ξ.s)) → W y = W y') ∧
      ∀ k : ℤ, m₁ < k → k < m₂ → sideRay D G ξ σ k 0 ∉ S →
        W (sideRay D G ξ σ k 0) ≠ W (sideRay D G ξ (!σ) k 0) := by
  classical
  obtain ⟨pt, hpt⟩ : ∃ pt : ℤ → ℤ × ℤ, ∀ k, pt k = xMinus D ξ k + xPlus D ξ k := ⟨_, fun _ => rfl⟩
  obtain ⟨cen, hcen⟩ : ∃ cen : ℤ → ℤ × ℤ, ∀ k, cen k = (2 : ℤ) • (crossAt D ξ k).q + (1, 1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨γ, -, hγs, hγd⟩ := hγ pt cen hpt hcen
  obtain ⟨β, -, hβs, -, -⟩ := hβ pt hpt
  have hsupp : ∀ z ∈ (γ.append β).support, TrapSupp D G ξ σ m₁ m₂ i j z := by
    intro z hz
    rcases (SimpleGraph.Walk.mem_support_append_iff γ β).1 hz with hz | hz
    · rcases hγs z hz with ⟨k, h1, h2, rfl⟩ | ⟨k, h1, h2, rfl⟩
      · exact Or.inl ⟨k, h1, h2, hpt k⟩
      · exact Or.inr (Or.inl ⟨k, h1, h2, hcen k⟩)
    · rcases hβs z hz with rfl | rfl | h | h | h | h
      · exact Or.inl ⟨m₁, le_rfl, hm.le, hpt m₁⟩
      · exact Or.inl ⟨m₂, hm.le, le_rfl, hpt m₂⟩
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hSph : ∀ y ∈ S, TrapPh D ξ σ y := by
    rw [hS]
    rintro y (⟨l, -, rfl⟩ | ⟨l, -, rfl⟩)
    · exact trapPh_sideRay hΩ hξ σ _ l
    · exact trapPh_sideRay hΩ hξ σ _ l
  refine ⟨fun y => Planar.winding (γ.append β) ((2 : ℤ) • y), ?_, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := Planar.exists_bound_list (γ.append β).support (fun v => |v.1| + |v.2|)
    refine ⟨|M| + 1, fun y hy => ?_⟩
    apply Planar.winding_eq_zero_of_notMem_Icc (γ.append β) (a := (-M, -M)) (b := (M, M))
    · intro v hv
      have h := hM v hv
      have h1 := abs_nonneg v.1
      have h2 := abs_nonneg v.2
      have h3 := neg_abs_le v.1
      have h4 := neg_abs_le v.2
      have h5 := le_abs_self v.1
      have h6 := le_abs_self v.2
      simp only [Set.mem_Icc, Prod.le_def]
      omega
    · have hy' : |M| + 1 ≤ |y.1| ∨ |M| + 1 ≤ |y.2| := by simpa [le_max_iff] using hy
      have e1 := abs_cases y.1
      have e2 := abs_cases y.2
      have e3 := abs_cases M
      simp only [Set.mem_Icc, Prod.le_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      omega
  · intro y y' hyy' hy hy' hph
    obtain ⟨h1, h2⟩ := trap_adj_double hyy'
    show Planar.winding (γ.append β) ((2 : ℤ) • y) = Planar.winding (γ.append β) ((2 : ℤ) • y')
    refine Planar.winding_eq_of_walk (γ.append β)
      (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)) ?_
    intro z hz hzc
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hy (trap_even_mem hS (hsupp _ hzc) rfl)
    · rcases trap_mid_mem hS (hsupp _ hzc) hyy' rfl with ⟨hyS, -⟩ | ⟨k, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
      · exact hy hyS
      · have := profile_xPlus_lt_lt_xMinus ξ k
        rw [e1, e2] at hph
        rcases hph with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith [this.1, this.2]
      · have := profile_xPlus_lt_lt_xMinus ξ k
        rw [e1, e2] at hph
        rcases hph with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith [this.1, this.2]
    · exact hy' (trap_even_mem hS (hsupp _ hzc) rfl)
  · intro k hk1 hk2 hkS
    have hxm : xMinus D ξ k ∉ S := fun h => by
      have : σ = false := trapPh_eq (hSph _ h) (trapPh_xMinus ξ k)
      subst this
      exact hkS h
    have hxp : xPlus D ξ k ∉ S := fun h => by
      have : σ = true := trapPh_eq (hSph _ h) (trapPh_xPlus ξ k)
      subst this
      exact hkS h
    have hk1' : k ≠ m₁ := ne_of_gt hk1
    have hk2' : k ≠ m₂ := ne_of_lt hk2
    have hptβ : pt k ∉ β.support := by
      intro h
      rcases hβs _ h with h1 | h1 | ⟨l, hl, h1⟩ | ⟨l, hl, h1⟩ | ⟨l, hl, h1⟩ | ⟨l, hl, h1⟩
      · have e1 := hγd k hk1.le hk2.le
        have e2 := hγd m₁ le_rfl hm.le
        rw [h1] at e1
        have e3 := congrArg List.length (e1.symm.trans e2)
        simp [hk1', hk2', hm.ne] at e3
      · have e1 := hγd k hk1.le hk2.le
        have e2 := hγd m₂ hm.le le_rfl
        rw [h1] at e1
        have e3 := congrArg List.length (e1.symm.trans e2)
        simp [hk1', hk2', hm.ne'] at e3
      · have h2 := trap_two_smul_parity (sideRay D G ξ σ m₁ l)
        have h3 := trap_adj_sum_parity (trap_xMinus_adj ξ k)
        rw [← hpt k, h1] at h3
        omega
      · have h2 := trap_two_smul_parity (sideRay D G ξ σ m₂ l)
        have h3 := trap_adj_sum_parity (trap_xMinus_adj ξ k)
        rw [← hpt k, h1] at h3
        omega
      · rcases trap_mid_eq (trap_xMinus_adj ξ k) (trap_sideRay_adj (G := G) ξ σ m₁ l)
          ((hpt k).symm.trans h1) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact trap_xMinus_xPlus_not ξ σ k ⟨e1 ▸ trapPh_sideRay hΩ hξ σ _ _,
            e2 ▸ trapPh_sideRay hΩ hξ σ _ _⟩
        · exact trap_xMinus_xPlus_not ξ σ k ⟨e1 ▸ trapPh_sideRay hΩ hξ σ _ _,
            e2 ▸ trapPh_sideRay hΩ hξ σ _ _⟩
      · rcases trap_mid_eq (trap_xMinus_adj ξ k) (trap_sideRay_adj (G := G) ξ σ m₂ l)
          ((hpt k).symm.trans h1) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact trap_xMinus_xPlus_not ξ σ k ⟨e1 ▸ trapPh_sideRay hΩ hξ σ _ _,
            e2 ▸ trapPh_sideRay hΩ hξ σ _ _⟩
        · exact trap_xMinus_xPlus_not ξ σ k ⟨e1 ▸ trapPh_sideRay hΩ hξ σ _ _,
            e2 ▸ trapPh_sideRay hΩ hξ σ _ _⟩
    have hβnil : (β.darts.map (·.toProd)).filter (fun e => e.1 = pt k ∨ e.2 = pt k) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      obtain ⟨dt, hdt, rfl⟩ := List.mem_map.1 he
      have h1 := SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts β hdt
      have h2 := SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts β hdt
      simp only [decide_eq_true_eq, not_or]
      exact ⟨fun h => hptβ (h ▸ h1), fun h => hptβ (h ▸ h2)⟩
    have hd1 : cen (k - 1) = pt k + step (crossAt D ξ k).i := by
      rw [hcen, hpt, trap_cen_pred, trap_pt_eq, two_smul]
      abel
    have hd2 : cen k = pt k - step (crossAt D ξ k).i := by
      rw [hcen, hpt, trap_pt_eq]
      abel
    have hMk : ((γ.append β).darts.map (·.toProd)).filter
        (fun e => e.1 = xMinus D ξ k + xPlus D ξ k ∨ e.2 = xMinus D ξ k + xPlus D ξ k) =
        [(xMinus D ξ k + xPlus D ξ k + step (crossAt D ξ k).i, xMinus D ξ k + xPlus D ξ k),
          (xMinus D ξ k + xPlus D ξ k, xMinus D ξ k + xPlus D ξ k - step (crossAt D ξ k).i)] := by
      rw [← hpt k, SimpleGraph.Walk.darts_append, List.map_append, List.filter_append, hβnil,
        List.append_nil]
      have e1 := hγd k hk1.le hk2.le
      rw [ite_eq_right hk1', ite_eq_right hk2', hd1, hd2] at e1
      rw [e1]
      rfl
    have hy : (2 : ℤ) • xMinus D ξ k ∉ (γ.append β).support := fun h =>
      hxm (trap_even_mem hS (hsupp _ h) rfl)
    have hy' : (2 : ℤ) • xPlus D ξ k ∉ (γ.append β).support := fun h =>
      hxp (trap_even_mem hS (hsupp _ h) rfl)
    have key := hT (γ.append β) (trap_xMinus_adj ξ k) (trap_adj_step (crossAt D ξ k).i)
      (trap_perp (crossAt D ξ k).q (crossAt D ξ k).i) hy hy' (Or.inl hMk)
    cases σ
    · exact key
    · exact fun h => key h.symm

theorem trapPh_same {ξ : CrossState D} {τ : Bool} {y y' : Vertex} (h : TrapPh D ξ τ y)
    (h' : TrapPh D ξ τ y') :
    (ξ.s < Profile D.b ξ.ω ξ.t y ∧ ξ.s < Profile D.b ξ.ω ξ.t y') ∨
      (Profile D.b ξ.ω ξ.t y < ξ.s ∧ Profile D.b ξ.ω ξ.t y' < ξ.s) := by
  cases τ
  · exact Or.inl ⟨trapPh_false.1 h, trapPh_false.1 h'⟩
  · exact Or.inr ⟨trapPh_true.1 h, trapPh_true.1 h'⟩

theorem trap_sideRay_injective (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (σ : Bool) (n : ℤ) : Function.Injective (sideRay D G ξ σ n) := by
  obtain ⟨⟨hlow, -⟩, ⟨hup, -⟩⟩ := tLower_tUpper_mem_nodes_route hΩ hξ.2.1 hξ.2.2
  cases σ
  · exact (AhlbergHoffman.Glue.isRay_planar (hΩ.metric _ hξ.2.1).1
      (hΩ.graph_tight _ hξ.2.1 _ hup (xMinus D ξ n)).1.1.2).injective
  · exact (AhlbergHoffman.Glue.isRay_planar (hΩ.metric _ hξ.2.1).1
      (hΩ.graph_tight _ hξ.2.1 _ hlow (xPlus D ξ n)).1.1.2).injective

/-- An injective lattice ray leaves every box. -/
theorem trap_exists_far {g : ℕ → Vertex} (hg : Function.Injective g) (R : ℤ) :
    ∃ k : ℕ, R ≤ max |(g k).1| |(g k).2| := by
  by_contra hcon
  push Not at hcon
  have hsub : Set.range g ⊆ Set.Icc ((-R, -R) : Vertex) (R, R) := by
    rintro _ ⟨k, rfl⟩
    have h := hcon k
    have h1 := lt_of_le_of_lt (le_max_left _ _) h
    have h2 := lt_of_le_of_lt (le_max_right _ _) h
    have e1 := abs_lt.1 h1
    have e2 := abs_lt.1 h2
    simp only [Set.mem_Icc, Prod.le_def]
    omega
  exact Set.infinite_range_of_injective hg ((Set.finite_Icc _ _).subset hsub)

/-- The conclusion of the winding number lemma for the closed curve (`exists_trapWinding_route`) for the data. -/
abbrev TrapWindingSpec (D : VarData) (G : ContourField) (ξ : CrossState D) (σ : Bool) (m₁ m₂ : ℤ)
    (i j : ℕ) : Prop :=
  ∀ S : Set Vertex, S = sideRay D G ξ σ m₁ '' Iic i ∪ sideRay D G ξ σ m₂ '' Iic j →
    ∃ W : Vertex → ℤ, (∃ R : ℤ, ∀ y : Vertex, R ≤ max |y.1| |y.2| → W y = 0) ∧
      (∀ y y' : Vertex, Planar.squareLattice.Adj y y' → y ∉ S → y' ∉ S →
        ((ξ.s < Profile D.b ξ.ω ξ.t y ∧ ξ.s < Profile D.b ξ.ω ξ.t y') ∨
          (Profile D.b ξ.ω ξ.t y < ξ.s ∧ Profile D.b ξ.ω ξ.t y' < ξ.s)) → W y = W y') ∧
      ∀ k : ℤ, m₁ < k → k < m₂ → sideRay D G ξ σ k 0 ∉ S →
        W (sideRay D G ξ σ k 0) ≠ W (sideRay D G ξ (!σ) k 0)

theorem exists_finiteTrap_route_of_trapWinding (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (σ : Bool) {m₁ m₂ : ℤ} {i j : ℕ}
    (hij : sideRay D G ξ σ m₁ i = sideRay D G ξ σ m₂ j) (hW : TrapWindingSpec D G ξ σ m₁ m₂ i j) :
    ∃ B : Finset Vertex, sideRay D G ξ σ m₁ i ∈ B ∧
      (∀ n : ℤ, m₁ < n → n < m₂ → sideRay D G ξ σ n 0 ∈ B) ∧
      ∀ y ∈ B, y ≠ sideRay D G ξ σ m₁ i →
        (if σ then Profile D.b ξ.ω ξ.t y < ξ.s else ξ.s < Profile D.b ξ.ω ξ.t y) →
          lineSucc D G ξ σ y ∈ B := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set Vertex,
      S = sideRay D G ξ σ m₁ '' Iic i ∪ sideRay D G ξ σ m₂ '' Iic j := ⟨_, rfl⟩
  obtain ⟨W, ⟨R, hR⟩, hconst, hjump⟩ := hW S hS
  have hSph : ∀ y ∈ S, TrapPh D ξ σ y := by
    rw [hS]
    rintro y (⟨l, -, rfl⟩ | ⟨l, -, rfl⟩)
    · exact trapPh_sideRay hΩ hξ σ _ l
    · exact trapPh_sideRay hΩ hξ σ _ l
  have hSfin : S.Finite := by
    rw [hS]
    exact ((Set.finite_Iic i).image _).union ((Set.finite_Iic j).image _)
  have hbox : {y : Vertex | W y ≠ 0} ⊆ Set.Icc ((-R, -R) : Vertex) (R, R) := by
    intro y hy
    by_contra hnot
    apply hy
    apply hR
    have e1 := abs_cases y.1
    have e2 := abs_cases y.2
    simp only [Set.mem_Icc, Prod.le_def, not_and_or, not_le] at hnot
    rw [le_max_iff]
    omega
  have hfin : ({y : Vertex | W y ≠ 0} ∪ S).Finite := ((Set.finite_Icc _ _).subset hbox).union hSfin
  have hwS : sideRay D G ξ σ m₁ i ∈ S := by
    rw [hS]
    exact Or.inl ⟨i, Set.mem_Iic.2 le_rfl, rfl⟩
  refine ⟨hfin.toFinset, hfin.mem_toFinset.2 (Or.inr hwS), ?_, ?_⟩
  · intro n hn1 hn2
    refine hfin.mem_toFinset.2 ?_
    by_cases hx : sideRay D G ξ σ n 0 ∈ S
    · exact Or.inr hx
    · refine Or.inl ?_
      have hne := hjump n hn1 hn2 hx
      have hnS : ∀ k, sideRay D G ξ (!σ) n k ∉ S := fun k hk =>
        trapPh_not_both ⟨hSph _ hk, trapPh_sideRay hΩ hξ (!σ) n k⟩
      have hconst' : ∀ k : ℕ, W (sideRay D G ξ (!σ) n k) = W (sideRay D G ξ (!σ) n 0) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [← ih]
          exact (hconst _ _ (trap_sideRay_adj ξ (!σ) n k) (hnS k) (hnS (k + 1))
            (trapPh_same (trapPh_sideRay hΩ hξ (!σ) n k) (trapPh_sideRay hΩ hξ (!σ) n (k + 1)))).symm
      obtain ⟨k, hk⟩ := trap_exists_far (trap_sideRay_injective hΩ hξ (!σ) n) R
      have h0 : W (sideRay D G ξ (!σ) n 0) = 0 := by
        rw [← hconst' k]
        exact hR _ hk
      intro hW0
      exact hne (hW0.trans h0.symm)
  · intro y hyB hyw hph
    have hy := hfin.mem_toFinset.1 hyB
    refine hfin.mem_toFinset.2 ?_
    by_cases hyS : y ∈ S
    · refine Or.inr ?_
      rw [hS] at hyS ⊢
      rcases hyS with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
      · have hli : l < i := lt_of_le_of_ne hl (fun h => hyw (h ▸ rfl))
        rw [trap_lineSucc_sideRay]
        exact Or.inl ⟨l + 1, hli, rfl⟩
      · have hlj : l < j := lt_of_le_of_ne hl (fun h => hyw (by rw [hij, h]))
        rw [trap_lineSucc_sideRay]
        exact Or.inr ⟨l + 1, hlj, rfl⟩
    · have hWy : W y ≠ 0 := by
        rcases hy with hy | hy
        · exact hy
        · exact absurd hy hyS
      have hph' : TrapPh D ξ σ y := hph
      have hs1 : TrapPh D ξ σ (lineSucc D G ξ σ y) := by
        have := trapPh_fieldRay hΩ hξ σ hph' 1
        exact this
      have hadj : Planar.squareLattice.Adj y (lineSucc D G ξ σ y) := by
        rw [← AhlbergHoffman.Glue.grid_eq_squareLattice]
        exact fieldRay_adj G ξ.ω (sideTime D ξ σ) y 0
      by_cases hy'S : lineSucc D G ξ σ y ∈ S
      · exact Or.inr hy'S
      · refine Or.inl ?_
        show W (lineSucc D G ξ σ y) ≠ 0
        rw [← hconst y _ hadj hyS hy'S (trapPh_same hph' hs1)]
        exact hWy

/-- The conclusion of the Jordan trap lemma (`exists_finiteTrap_route`) for the data. -/
abbrev TrapFiniteSpec (D : VarData) (G : ContourField) (ξ : CrossState D) (σ : Bool) (m₁ m₂ : ℤ)
    (i : ℕ) : Prop :=
  ∃ B : Finset Vertex, sideRay D G ξ σ m₁ i ∈ B ∧
    (∀ n : ℤ, m₁ < n → n < m₂ → sideRay D G ξ σ n 0 ∈ B) ∧
    ∀ y ∈ B, y ≠ sideRay D G ξ σ m₁ i →
      (if σ then Profile D.b ξ.ω ξ.t y < ξ.s else ξ.s < Profile D.b ξ.ω ξ.t y) →
        lineSucc D G ξ σ y ∈ B

theorem mem_range_sideRay_of_firstCommon_route_of_finiteTrap
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (σ : Bool)
    {m₁ n m₂ : ℤ} (h₁ : m₁ < n) (h₂ : n < m₂) {i : ℕ}
    (hB : TrapFiniteSpec D G ξ σ m₁ m₂ i) :
    sideRay D G ξ σ m₁ i ∈ Set.range (sideRay D G ξ σ n) := by
  obtain ⟨B, -, hnB, hclosed⟩ := hB
  by_contra hw
  have hall : ∀ k : ℕ, sideRay D G ξ σ n k ∈ B := by
    intro k
    induction k with
    | zero => exact hnB n h₁ h₂
    | succ k ih =>
      have hne : sideRay D G ξ σ n k ≠ sideRay D G ξ σ m₁ i := fun h => hw ⟨k, h⟩
      have := hclosed _ ih hne (trapPh_sideRay hΩ hξ σ n k)
      rwa [trap_lineSucc_sideRay] at this
  exact Set.infinite_range_of_injective (trap_sideRay_injective hΩ hξ σ n)
    (B.finite_toSet.subset (by rintro _ ⟨k, rfl⟩; exact hall k))

theorem exists_finiteTrap_route_of_walks (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (σ : Bool) {m₁ m₂ : ℤ} (hm : m₁ < m₂) {i j : ℕ}
    (hij : sideRay D G ξ σ m₁ i = sideRay D G ξ σ m₂ j)
    (hfirst : ∀ i' < i, ∀ j' : ℕ, sideRay D G ξ σ m₁ i' ≠ sideRay D G ξ σ m₂ j')
    (hγ : TrapOrbitWalk D ξ m₁ m₂) (hβ : TrapClosingWalk D G ξ σ m₁ m₂ i j) (hT : TrapTransversal) :
    TrapFiniteSpec D G ξ σ m₁ m₂ i :=
  exists_finiteTrap_route_of_trapWinding hΩ hξ σ hij fun S hS =>
    exists_trapWinding_route_of_walks hΩ hξ σ hm hij hfirst S hS hγ hβ hT

theorem mem_range_sideRay_of_firstCommon_route_of_walks (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (σ : Bool) {m₁ n m₂ : ℤ} (h₁ : m₁ < n) (h₂ : n < m₂)
    {i j : ℕ} (hij : sideRay D G ξ σ m₁ i = sideRay D G ξ σ m₂ j)
    (hfirst : ∀ i' < i, ∀ j' : ℕ, sideRay D G ξ σ m₁ i' ≠ sideRay D G ξ σ m₂ j')
    (hγ : TrapOrbitWalk D ξ m₁ m₂) (hβ : TrapClosingWalk D G ξ σ m₁ m₂ i j) (hT : TrapTransversal) :
    sideRay D G ξ σ m₁ i ∈ Set.range (sideRay D G ξ σ n) :=
  mem_range_sideRay_of_firstCommon_route_of_finiteTrap hΩ hξ σ h₁ h₂
    (exists_finiteTrap_route_of_walks hΩ hξ σ (h₁.trans h₂) hij hfirst hγ hβ hT)

end Winding

/-! ### The three statements above under their route names (inputs from `Route.TrapWalks`) -/

/-- The winding number of the closed curve of the Jordan trap. -/
theorem exists_trapWinding_route {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (σ : Bool) {m₁ m₂ : ℤ} (hm : m₁ < m₂) {i j : ℕ}
    (hij : sideRay D G ξ σ m₁ i = sideRay D G ξ σ m₂ j)
    (hfirst : ∀ i' < i, ∀ j' : ℕ, sideRay D G ξ σ m₁ i' ≠ sideRay D G ξ σ m₂ j')
    (S : Set Vertex) (hS : S = sideRay D G ξ σ m₁ '' Iic i ∪ sideRay D G ξ σ m₂ '' Iic j) :
    ∃ W : Vertex → ℤ, (∃ R : ℤ, ∀ y : Vertex, R ≤ max |y.1| |y.2| → W y = 0) ∧
      (∀ y y' : Vertex, Planar.squareLattice.Adj y y' → y ∉ S → y' ∉ S →
        ((ξ.s < Profile D.b ξ.ω ξ.t y ∧ ξ.s < Profile D.b ξ.ω ξ.t y') ∨
          (Profile D.b ξ.ω ξ.t y < ξ.s ∧ Profile D.b ξ.ω ξ.t y' < ξ.s)) → W y = W y') ∧
      ∀ k : ℤ, m₁ < k → k < m₂ → sideRay D G ξ σ k 0 ∉ S →
        W (sideRay D G ξ σ k 0) ≠ W (sideRay D G ξ (!σ) k 0) :=
  exists_trapWinding_route_of_walks hΩ hξ σ hm hij hfirst S hS (exists_orbitWalk_route hΩ hξ hm)
    (exists_closingWalk_route hΩ hξ σ hm hij hfirst) (fun c => winding_ne_of_transversal_route c)

/-- The Jordan trap is a finite set closed under the successor in the phase of `σ`
until the first common vertex. -/
theorem exists_finiteTrap_route {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (σ : Bool) {m₁ m₂ : ℤ} (hm : m₁ < m₂) {i j : ℕ}
    (hij : sideRay D G ξ σ m₁ i = sideRay D G ξ σ m₂ j)
    (hfirst : ∀ i' < i, ∀ j' : ℕ, sideRay D G ξ σ m₁ i' ≠ sideRay D G ξ σ m₂ j') :
    ∃ B : Finset Vertex, sideRay D G ξ σ m₁ i ∈ B ∧
      (∀ n : ℤ, m₁ < n → n < m₂ → sideRay D G ξ σ n 0 ∈ B) ∧
      ∀ y ∈ B, y ≠ sideRay D G ξ σ m₁ i →
        (if σ then Profile D.b ξ.ω ξ.t y < ξ.s else ξ.s < Profile D.b ξ.ω ξ.t y) →
          lineSucc D G ξ σ y ∈ B :=
  exists_finiteTrap_route_of_walks hΩ hξ σ hm hij hfirst (exists_orbitWalk_route hΩ hξ hm)
    (exists_closingWalk_route hΩ hξ σ hm hij hfirst) (fun c => winding_ne_of_transversal_route c)

/-- Every ray `g_n^σ`, `m₁ < n < m₂`, passes through the first
common vertex of `g_{m₁}^σ` and `g_{m₂}^σ`. -/
theorem mem_range_sideRay_of_firstCommon_route {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (σ : Bool) {m₁ n m₂ : ℤ} (h₁ : m₁ < n) (h₂ : n < m₂)
    {i j : ℕ} (hij : sideRay D G ξ σ m₁ i = sideRay D G ξ σ m₂ j)
    (hfirst : ∀ i' < i, ∀ j' : ℕ, sideRay D G ξ σ m₁ i' ≠ sideRay D G ξ σ m₂ j') :
    sideRay D G ξ σ m₁ i ∈ Set.range (sideRay D G ξ σ n) :=
  mem_range_sideRay_of_firstCommon_route_of_walks hΩ hξ σ h₁ h₂ hij hfirst
    (exists_orbitWalk_route hΩ hξ (h₁.trans h₂)) (exists_closingWalk_route hΩ hξ σ (h₁.trans h₂) hij hfirst)
    (fun c => winding_ne_of_transversal_route c)

end AhlbergHoffman.A2.PartE
