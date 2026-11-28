/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.PlusSideSymmetricFinite
public import AhlbergHoffman.A2.PartE.Route.Trap

/-!
# Marked trapping winding

Parity separates doubled vertices, edge midpoints and
cell centres. A transversal crossing forces a nonzero winding jump.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCoalescenceAux

variable {C : Canon} {J : Chart} {O : OneSided} {D : MarkedVarData} {G : MarkedArrows}

theorem markedTrap_xMinus_adj {D : MarkedVarData} (ξ : MarkedState D) (k : ℤ) :
    Planar.squareLattice.Adj (markedXMinus D ξ k) (markedXPlus D ξ k) :=
  PartE.trap_corner_adj _ _

theorem markedTrap_pt_eq {D : MarkedVarData} (ξ : MarkedState D) (k : ℤ) :
    markedXMinus D ξ k + markedXPlus D ξ k = (2 : ℤ) • (markedAt D ξ k).q + (1, 1) + step (markedAt D ξ k).i := by
  unfold markedXMinus markedXPlus
  generalize (markedAt D ξ k).i = i
  generalize (markedAt D ξ k).q = q
  obtain ⟨a, b⟩ := q
  fin_cases i <;> simp [corner, step] <;> omega

theorem markedTrap_cen_pred {D : MarkedVarData} (ξ : MarkedState D) (k : ℤ) :
    (2 : ℤ) • (markedAt D ξ (k - 1)).q + (1, 1) =
      (2 : ℤ) • (markedAt D ξ k).q + (1, 1) + (2 : ℤ) • step (markedAt D ξ k).i := by
  have h : markedAt D ξ (k - 1) = (markedPerm D).symm (markedAt D ξ k) := by
    rw [← markedAt_neg_one, ← markedAt_add]; congr 1; ring
  rw [h]
  change (2 : ℤ) • (crossingSuccessor (D.lAt (markedAt D ξ k).ρ)
    (D.bAt (markedAt D ξ k).ρ) (markedAt D ξ k).state).q + (1, 1) = _
  simp only [crossingSuccessor, succData]
  change (2 : ℤ) • ((markedAt D ξ k).q + step (markedAt D ξ k).i) + (1, 1) = _
  obtain ⟨a, b⟩ := (markedAt D ξ k).q
  generalize step (markedAt D ξ k).i = d
  obtain ⟨c, e⟩ := d
  ext <;> simp <;> omega

/-- The possible vertices of the closed curve of the Jordan trap. -/
def MarkedTrapSupport (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows) (ξ : MarkedState D) (σ : Bool) (m₁ m₂ : ℤ) (i j : ℕ)
    (h : markedSideDomain C J O D σ ξ) (z : ℤ × ℤ) : Prop :=
  (∃ k : ℤ, m₁ ≤ k ∧ k ≤ m₂ ∧ z = markedXMinus D ξ k + markedXPlus D ξ k) ∨
  (∃ k : ℤ, m₁ ≤ k ∧ k < m₂ ∧ z = (2 : ℤ) • (markedAt D ξ k).q + (1, 1)) ∨
  (∃ l ≤ i, z = (2 : ℤ) • markedSideRay C J O D G σ ξ m₁ h l) ∨ (∃ l ≤ j, z = (2 : ℤ) • markedSideRay C J O D G σ ξ m₂ h l) ∨
  (∃ l < i, z = markedSideRay C J O D G σ ξ m₁ h l + markedSideRay C J O D G σ ξ m₁ h (l + 1)) ∨
  ∃ l < j, z = markedSideRay C J O D G σ ξ m₂ h l + markedSideRay C J O D G σ ξ m₂ h (l + 1)

theorem markedTrap_sideRay_adj (ξ : MarkedState D) (σ : Bool) (n : ℤ) (h : markedSideDomain C J O D σ ξ) (k : ℕ) :
    Planar.squareLattice.Adj (markedSideRay C J O D G σ ξ n h k) (markedSideRay C J O D G σ ξ n h (k + 1)) := by
  rw [← AhlbergHoffman.Glue.grid_eq_squareLattice]
  cases σ
  · exact PartE.fieldRay_adj (fun ω u => G ω ξ.ρ u) _ _ _ k
  · exact PartE.fieldRay_adj (fun ω u => G ω ξ.ρ u) _ _ _ k

theorem markedTrap_even_mem {ξ : MarkedState D} {σ : Bool} {m₁ m₂ : ℤ} {i j : ℕ} {S : Set Vertex}
    {h : markedSideDomain C J O D σ ξ}
    (hS : S = markedSideRay C J O D G σ ξ m₁ h '' Iic i ∪ markedSideRay C J O D G σ ξ m₂ h '' Iic j) {z y : ℤ × ℤ}
    (hz : MarkedTrapSupport C J O D G ξ σ m₁ m₂ i j h z) (hzy : z = (2 : ℤ) • y) : y ∈ S := by
  have h2 := PartE.trap_two_smul_parity y
  rcases hz with ⟨k, -, -, hk⟩ | ⟨k, -, -, hk⟩ | ⟨l, hl, hk⟩ | ⟨l, hl, hk⟩ | ⟨l, hl, hk⟩ | ⟨l, hl, hk⟩
  · have h1 := PartE.trap_adj_sum_parity (markedTrap_xMinus_adj ξ k)
    rw [← hk, hzy] at h1
    omega
  · have h1 := PartE.trap_cen_parity (markedAt D ξ k).q
    rw [← hk, hzy] at h1
    omega
  · rw [hS]
    exact Or.inl ⟨l, hl, (PartE.trap_two_smul_inj (hzy.symm.trans hk)).symm⟩
  · rw [hS]
    exact Or.inr ⟨l, hl, (PartE.trap_two_smul_inj (hzy.symm.trans hk)).symm⟩
  · have h1 := PartE.trap_adj_sum_parity (markedTrap_sideRay_adj (G := G) ξ σ m₁ h l)
    rw [← hk, hzy] at h1
    omega
  · have h1 := PartE.trap_adj_sum_parity (markedTrap_sideRay_adj (G := G) ξ σ m₂ h l)
    rw [← hk, hzy] at h1
    omega

theorem markedTrap_mid_mem {ξ : MarkedState D} {σ : Bool} {m₁ m₂ : ℤ} {i j : ℕ} {S : Set Vertex}
    {h : markedSideDomain C J O D σ ξ}
    (hS : S = markedSideRay C J O D G σ ξ m₁ h '' Iic i ∪ markedSideRay C J O D G σ ξ m₂ h '' Iic j) {z y y' : ℤ × ℤ}
    (hz : MarkedTrapSupport C J O D G ξ σ m₁ m₂ i j h z) (hyy' : Planar.squareLattice.Adj y y') (hzy : z = y + y') :
    (y ∈ S ∧ y' ∈ S) ∨ ∃ k : ℤ, (y = markedXMinus D ξ k ∧ y' = markedXPlus D ξ k) ∨
      (y = markedXPlus D ξ k ∧ y' = markedXMinus D ξ k) := by
  have h2 := PartE.trap_adj_sum_parity hyy'
  rcases hz with ⟨k, -, -, hk⟩ | ⟨k, -, -, hk⟩ | ⟨l, hl, hk⟩ | ⟨l, hl, hk⟩ | ⟨l, hl, hk⟩ | ⟨l, hl, hk⟩
  · rcases PartE.trap_mid_eq (markedTrap_xMinus_adj ξ k) hyy' (hk.symm.trans hzy) with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact Or.inr ⟨k, Or.inl ⟨h1.symm, h3.symm⟩⟩
    · exact Or.inr ⟨k, Or.inr ⟨h3.symm, h1.symm⟩⟩
  · have h1 := PartE.trap_cen_parity (markedAt D ξ k).q
    rw [← hk, hzy] at h1
    omega
  · have h1 := PartE.trap_two_smul_parity (markedSideRay C J O D G σ ξ m₁ h l)
    rw [← hk, hzy] at h1
    omega
  · have h1 := PartE.trap_two_smul_parity (markedSideRay C J O D G σ ξ m₂ h l)
    rw [← hk, hzy] at h1
    omega
  · rw [hS]
    rcases PartE.trap_mid_eq (markedTrap_sideRay_adj (G := G) ξ σ m₁ h l) hyy' (hk.symm.trans hzy) with
      ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact Or.inl ⟨Or.inl ⟨l, by simp; omega, h1⟩, Or.inl ⟨l + 1, by simp; omega, h3⟩⟩
    · exact Or.inl ⟨Or.inl ⟨l + 1, by simp; omega, h3⟩, Or.inl ⟨l, by simp; omega, h1⟩⟩
  · rw [hS]
    rcases PartE.trap_mid_eq (markedTrap_sideRay_adj (G := G) ξ σ m₂ h l) hyy' (hk.symm.trans hzy) with
      ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact Or.inl ⟨Or.inr ⟨l, by simp; omega, h1⟩, Or.inr ⟨l + 1, by simp; omega, h3⟩⟩
    · exact Or.inl ⟨Or.inr ⟨l + 1, by simp; omega, h3⟩, Or.inr ⟨l, by simp; omega, h1⟩⟩

end MarkedCoalescenceAux

open MarkedCoalescenceAux

/-- The closed orbit and ray walk has finite winding support and jumps across
all intermediate crossed edges. The conclusion is conditional on its walk and phase inputs. -/
theorem Route.F824 (hF822 : Stmt.F822) (hF823 : Stmt.F823)
    (hF807 : Stmt.F807) : Stmt.F824 := by
  classical
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ₀ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG
  have ho := hF822 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  have hb := hF823 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  have hp := hF807 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  filter_upwards [ho, hb, hp] with ω ho hb hp
  intro ξ hω hξ σ hdσ h' m₁ m₂ hm i j hij hfirst S hS
  subst ω
  have hl : markedSideDomain C J O D true ξ := by
    cases σ
    · exact h'
    · exact hdσ
  have hu : markedSideDomain C J O D false ξ := by
    cases σ
    · exact hdσ
    · exact h'
  let ph := fun (τ : Bool) (y : Vertex) =>
    if τ then Profile (D.bAt ξ.ρ) ξ.ω ξ.t y < ξ.s else ξ.s < Profile (D.bAt ξ.ρ) ξ.ω ξ.t y
  have hph (n : ℤ) (k : ℕ) : ph σ (markedSideRay C J O D G σ ξ n hdσ k) := by
    cases σ
    · exact (hp ξ rfl hξ hl hu (markedXMinus D ξ n)).1
        (profile_markedXPlus_lt_lt_markedXMinus ξ n).2 k
    · exact (hp ξ rfl hξ hl hu (markedXPlus D ξ n)).2
        (profile_markedXPlus_lt_lt_markedXMinus ξ n).1 k
  have heq {τ τ' : Bool} {y : Vertex} (ha : ph τ y) (hb : ph τ' y) : τ = τ' := by
    cases τ <;> cases τ' <;> first | rfl | (exfalso; exact lt_asymm ha hb)
  have hminus (n : ℤ) : ph false (markedXMinus D ξ n) :=
    (profile_markedXPlus_lt_lt_markedXMinus ξ n).2
  have hplus (n : ℤ) : ph true (markedXPlus D ξ n) :=
    (profile_markedXPlus_lt_lt_markedXMinus ξ n).1
  have hnot (n : ℤ) : ¬ (ph σ (markedXMinus D ξ n) ∧ ph σ (markedXPlus D ξ n)) := by
    rintro ⟨ha, hb⟩
    have e1 := heq ha (hminus n)
    have e2 := heq hb (hplus n)
    exact Bool.false_ne_true (e1.symm.trans e2)
  obtain ⟨pt, hpt⟩ : ∃ pt : ℤ → ℤ × ℤ, ∀ k, pt k = markedXMinus D ξ k + markedXPlus D ξ k := ⟨_, fun _ => rfl⟩
  obtain ⟨cen, hcen⟩ : ∃ cen : ℤ → ℤ × ℤ, ∀ k, cen k = (2 : ℤ) • (markedAt D ξ k).q + (1, 1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨γ, -, hγs, hγd⟩ := ho ξ rfl hξ m₁ m₂ hm pt cen hpt hcen
  obtain ⟨β, -, hβs, -, -⟩ := hb ξ rfl hξ σ hdσ m₁ m₂ hm i j hij hfirst pt hpt
  have hsupp : ∀ z ∈ (γ.append β).support, MarkedTrapSupport C J O D G ξ σ m₁ m₂ i j hdσ z := by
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
  have hSph : ∀ y ∈ S, ph σ y := by
    rw [hS]
    rintro y (⟨l, -, rfl⟩ | ⟨l, -, rfl⟩)
    · exact hph _ l
    · exact hph _ l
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
    obtain ⟨h1, h2⟩ := PartE.trap_adj_double hyy'
    show Planar.winding (γ.append β) ((2 : ℤ) • y) = Planar.winding (γ.append β) ((2 : ℤ) • y')
    refine Planar.winding_eq_of_walk (γ.append β)
      (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)) ?_
    intro z hz hzc
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hy (markedTrap_even_mem hS (hsupp _ hzc) rfl)
    · rcases markedTrap_mid_mem hS (hsupp _ hzc) hyy' rfl with ⟨hyS, -⟩ | ⟨k, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
      · exact hy hyS
      · have := profile_markedXPlus_lt_lt_markedXMinus ξ k
        rw [e1, e2] at hph
        rcases hph with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith [this.1, this.2]
      · have := profile_markedXPlus_lt_lt_markedXMinus ξ k
        rw [e1, e2] at hph
        rcases hph with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith [this.1, this.2]
    · exact hy' (markedTrap_even_mem hS (hsupp _ hzc) rfl)
  · intro k hk1 hk2 hkS
    have hxm : markedXMinus D ξ k ∉ S := fun hyS => by
      have : σ = false := heq (hSph _ hyS) (hminus k)
      subst this
      exact hkS hyS
    have hxp : markedXPlus D ξ k ∉ S := fun hyS => by
      have : σ = true := heq (hSph _ hyS) (hplus k)
      subst this
      exact hkS hyS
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
      · have h2 := PartE.trap_two_smul_parity (markedSideRay C J O D G σ ξ m₁ hdσ l)
        have h3 := PartE.trap_adj_sum_parity (markedTrap_xMinus_adj ξ k)
        rw [← hpt k, h1] at h3
        omega
      · have h2 := PartE.trap_two_smul_parity (markedSideRay C J O D G σ ξ m₂ hdσ l)
        have h3 := PartE.trap_adj_sum_parity (markedTrap_xMinus_adj ξ k)
        rw [← hpt k, h1] at h3
        omega
      · rcases PartE.trap_mid_eq (markedTrap_xMinus_adj ξ k) (markedTrap_sideRay_adj (G := G) ξ σ m₁ hdσ l)
          ((hpt k).symm.trans h1) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact hnot k ⟨e1 ▸ hph _ _,
            e2 ▸ hph _ _⟩
        · exact hnot k ⟨e1 ▸ hph _ _,
            e2 ▸ hph _ _⟩
      · rcases PartE.trap_mid_eq (markedTrap_xMinus_adj ξ k) (markedTrap_sideRay_adj (G := G) ξ σ m₂ hdσ l)
          ((hpt k).symm.trans h1) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact hnot k ⟨e1 ▸ hph _ _,
            e2 ▸ hph _ _⟩
        · exact hnot k ⟨e1 ▸ hph _ _,
            e2 ▸ hph _ _⟩
    have hβnil : (β.darts.map (·.toProd)).filter (fun e => e.1 = pt k ∨ e.2 = pt k) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      obtain ⟨dt, hdt, rfl⟩ := List.mem_map.1 he
      have h1 := SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts β hdt
      have h2 := SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts β hdt
      simp only [decide_eq_true_eq, not_or]
      exact ⟨fun h => hptβ (h ▸ h1), fun h => hptβ (h ▸ h2)⟩
    have hd1 : cen (k - 1) = pt k + step (markedAt D ξ k).i := by
      rw [hcen, hpt, markedTrap_cen_pred, markedTrap_pt_eq, two_smul]
      abel
    have hd2 : cen k = pt k - step (markedAt D ξ k).i := by
      rw [hcen, hpt, markedTrap_pt_eq]
      abel
    have hMk : ((γ.append β).darts.map (·.toProd)).filter
        (fun e => e.1 = markedXMinus D ξ k + markedXPlus D ξ k ∨ e.2 = markedXMinus D ξ k + markedXPlus D ξ k) =
        [(markedXMinus D ξ k + markedXPlus D ξ k + step (markedAt D ξ k).i, markedXMinus D ξ k + markedXPlus D ξ k),
          (markedXMinus D ξ k + markedXPlus D ξ k, markedXMinus D ξ k + markedXPlus D ξ k - step (markedAt D ξ k).i)] := by
      rw [← hpt k, SimpleGraph.Walk.darts_append, List.map_append, List.filter_append, hβnil,
        List.append_nil]
      have e1 := hγd k hk1.le hk2.le
      rw [ite_eq_right hk1', ite_eq_right hk2', hd1, hd2] at e1
      rw [e1]
      rfl
    have hy : (2 : ℤ) • markedXMinus D ξ k ∉ (γ.append β).support := fun h =>
      hxm (markedTrap_even_mem hS (hsupp _ h) rfl)
    have hy' : (2 : ℤ) • markedXPlus D ξ k ∉ (γ.append β).support := fun h =>
      hxp (markedTrap_even_mem hS (hsupp _ h) rfl)
    have key := PartE.winding_ne_of_transversal_route (γ.append β) (markedTrap_xMinus_adj ξ k) (PartE.trap_adj_step (markedAt D ξ k).i)
      (PartE.trap_perp (markedAt D ξ k).q (markedAt D ξ k).i) hy hy' (Or.inl hMk)
    cases σ
    · exact key
    · exact fun h => key h.symm

end AhlbergHoffman.A2.PartF
