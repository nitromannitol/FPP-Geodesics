/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValues
public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValuesInterior
public import AhlbergHoffman.A2.PartF.Stmt.VarParam

/-!
# Chain estimates for the variation function

For `g₁ ⪯ g₂` in `𝒯_ρ` the chain supremum up to `g₂` dominates
the chain supremum up to `g₁` plus the single jump from `g₁` to `g₂`, edge by edge. Summing with the weights
`c_e` gives `V_ρ(g₁) + ∑_e c_e |B_{g₂}(e) - B_{g₁}(e)| ≤ V_ρ(g₂)`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamAux

/-- The weighted `ℓ¹` distance of two cocycles on the positively oriented edges. -/
noncomputable def cocDist (b b' : Cocycle) : ℝ≥0∞ :=
  ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff e) * ENNReal.ofReal |edgeValue b' e - edgeValue b e|

theorem cocDist_comm (b b' : Cocycle) : cocDist b b' = cocDist b' b := by
  unfold cocDist
  exact tsum_congr fun e => by rw [abs_sub_comm]

theorem cocDist_self (b : Cocycle) : cocDist b b = 0 := by
  unfold cocDist
  simp

theorem cocDist_triangle (b b' b'' : Cocycle) :
    cocDist b b'' ≤ cocDist b b' + cocDist b' b'' := by
  unfold cocDist
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun e => ?_
  rw [← mul_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine mul_le_mul_right ?_ _
  refine ENNReal.ofReal_le_ofReal ?_
  have := abs_add_le (edgeValue b' e - edgeValue b e) (edgeValue b'' e - edgeValue b' e)
  rw [show edgeValue b' e - edgeValue b e + (edgeValue b'' e - edgeValue b' e) =
    edgeValue b'' e - edgeValue b e by ring] at this
  exact this

theorem edge_le_cocDist (b b' : Cocycle) (e : EdgeIndex) :
    ENNReal.ofReal (edgeCoeff e) * ENNReal.ofReal |edgeValue b' e - edgeValue b e| ≤ cocDist b b' :=
  ENNReal.le_tsum (f := fun e => ENNReal.ofReal (edgeCoeff e) *
    ENNReal.ofReal |edgeValue b' e - edgeValue b e|) e

/-- The Busemann cocycle of a ray, `0` for a function that is not a ray of its root. -/
noncomputable def cocOf (ω : Config) (g : Ray) : Cocycle := by
  classical
  exact if h : g ∈ rays ω (g 0) then rayCocycle ω g h else fun _ _ => 0

theorem cocOf_of_mem {ω : Config} {g : Ray} (h : g ∈ rays ω (g 0)) : cocOf ω g = rayCocycle ω g h := by
  unfold cocOf
  exact dite_eq_left h

/-- The data of a chain `G_{ρ+}(0) ⪯ f₀ ⪯ ⋯ ⪯ f_N ⪯ g` of elements of `𝒯_ρ` (the index set of
`edgeVariation`). -/
def ValidChain (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) (g : Ray) {N : ℕ}
    (f : Fin (N + 1) → Ray) : Prop :=
  (∀ i, f i ∈ varFamily C J O ω ρ) ∧ cutLE C J ω 0 (O.Gp ρ ω 0) (f 0) ∧
    (∀ i : Fin N, cutLE C J ω 0 (f i.castSucc) (f i.succ)) ∧ cutLE C J ω 0 (f (Fin.last N)) g

/-- The sum over a chain, written with the total function `cocOf`. -/
noncomputable def chainSum (ω : Config) (e : EdgeIndex) {N : ℕ} (f : Fin (N + 1) → Ray) : ℝ≥0∞ :=
  ∑ i : Fin N, ENNReal.ofReal |edgeValue (cocOf ω (f i.succ)) e - edgeValue (cocOf ω (f i.castSucc)) e|

theorem edgeVariation_eq_iSup (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) (g : Ray)
    (e : EdgeIndex) :
    edgeVariation C J O ω ρ g e =
      ⨆ (N : ℕ) (f : Fin (N + 1) → Ray) (_ : ValidChain C J O ω ρ g f), chainSum ω e f := by
  unfold edgeVariation
  apply le_antisymm
  · refine iSup_le fun N => iSup_le fun f => iSup_le fun hf => iSup_le fun hord => ?_
    refine le_iSup_of_le N (le_iSup_of_le f (le_iSup_of_le ⟨hf, hord.1, hord.2.1, hord.2.2⟩ ?_))
    unfold chainSum
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [cocOf_of_mem (hf i.succ).1, cocOf_of_mem (hf i.castSucc).1]
  · refine iSup_le fun N => iSup_le fun f => iSup_le fun hv => ?_
    refine le_iSup_of_le N (le_iSup_of_le f (le_iSup_of_le hv.1
      (le_iSup_of_le ⟨hv.2.1, hv.2.2.1, hv.2.2.2⟩ ?_)))
    unfold chainSum
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [cocOf_of_mem (hv.1 i.succ).1, cocOf_of_mem (hv.1 i.castSucc).1]

theorem chainSum_le_edgeVariation {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    {g : Ray} {e : EdgeIndex} {N : ℕ} {f : Fin (N + 1) → Ray} (h : ValidChain C J O ω ρ g f) :
    chainSum ω e f ≤ edgeVariation C J O ω ρ g e := by
  rw [edgeVariation_eq_iSup]
  exact le_iSup_of_le N (le_iSup_of_le f (le_iSup_of_le h le_rfl))

theorem edgeVariation_le_of_chains {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    {g : Ray} {e : EdgeIndex} {X : ℝ≥0∞}
    (h : ∀ (N : ℕ) (f : Fin (N + 1) → Ray), ValidChain C J O ω ρ g f → chainSum ω e f ≤ X) :
    edgeVariation C J O ω ρ g e ≤ X := by
  rw [edgeVariation_eq_iSup]
  exact iSup_le fun N => iSup_le fun f => iSup_le fun hf => h N f hf

theorem validChain_mono {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope} {g g' : Ray}
    {N : ℕ} {f : Fin (N + 1) → Ray} (h : ValidChain C J O ω ρ g f) (hgg : cutLE C J ω 0 g g') :
    ValidChain C J O ω ρ g' f :=
  ⟨h.1, h.2.1, h.2.2.1, PartD.EndsLE.trans h.2.2.2 hgg⟩

theorem edgeVariation_mono {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    {g g' : Ray} (h : cutLE C J ω 0 g g') (e : EdgeIndex) :
    edgeVariation C J O ω ρ g e ≤ edgeVariation C J O ω ρ g' e :=
  edgeVariation_le_of_chains fun _ _ hf => chainSum_le_edgeVariation (validChain_mono hf h)

theorem varValue_mono {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope} {g g' : Ray}
    (h : cutLE C J ω 0 g g') : varValue C J O ω ρ g ≤ varValue C J O ω ρ g' :=
  ENNReal.tsum_le_tsum fun e => mul_le_mul_right (edgeVariation_mono h e) _

theorem chainSum_snoc (ω : Config) (e : EdgeIndex) {N : ℕ} (f : Fin (N + 1) → Ray) (x : Ray) :
    chainSum ω e (Fin.snoc f x : Fin (N + 2) → Ray) =
      chainSum ω e f + ENNReal.ofReal |edgeValue (cocOf ω x) e - edgeValue (cocOf ω (f (Fin.last N))) e| := by
  unfold chainSum
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
  · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]

theorem validChain_snoc {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope} {g' x : Ray}
    {N : ℕ} {f : Fin (N + 1) → Ray} (h : ValidChain C J O ω ρ x f) (hx : x ∈ varFamily C J O ω ρ)
    (hxg : cutLE C J ω 0 x g') : ValidChain C J O ω ρ g' (Fin.snoc f x : Fin (N + 2) → Ray) := by
  refine ⟨fun i => ?_, ?_, fun i => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hx
    · simpa only [Fin.snoc_castSucc] using h.1 j
  · have : (Fin.snoc f x : Fin (N + 2) → Ray) 0 = f 0 := by
      have := Fin.snoc_castSucc (α := fun _ => Ray) x f (0 : Fin (N + 1))
      simpa only [Fin.castSucc_zero] using this
    rw [this]
    exact h.2.1
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      exact h.2.2.2
    · simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
      exact h.2.2.1 j
  · simpa only [Fin.snoc_last] using hxg

theorem edgeVariation_add_le {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    {g₁ g₂ : Ray} (h₁ : g₁ ∈ varFamily C J O ω ρ) (h₂ : g₂ ∈ varFamily C J O ω ρ)
    (hlow : cutLE C J ω 0 (O.Gp ρ ω 0) g₁) (h12 : cutLE C J ω 0 g₁ g₂) (e : EdgeIndex) :
    edgeVariation C J O ω ρ g₁ e +
      ENNReal.ofReal |edgeValue (cocOf ω g₂) e - edgeValue (cocOf ω g₁) e| ≤
        edgeVariation C J O ω ρ g₂ e := by
  set a := ENNReal.ofReal |edgeValue (cocOf ω g₂) e - edgeValue (cocOf ω g₁) e| with ha
  have hrefl : ∀ g : Ray, cutLE C J ω 0 g g := fun g => Or.inl ⟨0, 0, fun _ => rfl⟩
  have key : ∀ (N : ℕ) (f : Fin (N + 1) → Ray), ValidChain C J O ω ρ g₁ f →
      chainSum ω e f + a ≤ edgeVariation C J O ω ρ g₂ e := by
    intro N f hf
    have hf₁ : ValidChain C J O ω ρ g₂ (Fin.snoc f g₁ : Fin (N + 2) → Ray) :=
      validChain_snoc hf h₁ h12
    have hf₂ : ValidChain C J O ω ρ g₂ (Fin.snoc (Fin.snoc f g₁ : Fin (N + 2) → Ray) g₂ :
        Fin (N + 3) → Ray) := validChain_snoc hf₁ h₂ (hrefl g₂)
    have hsum := chainSum_snoc ω e (Fin.snoc f g₁ : Fin (N + 2) → Ray) g₂
    have hsum₁ := chainSum_snoc ω e f g₁
    rw [Fin.snoc_last] at hsum
    have hle := chainSum_le_edgeVariation (e := e) hf₂
    refine le_trans ?_ hle
    rw [hsum, hsum₁]
    exact add_le_add (le_self_add) le_rfl
  have hne : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have ha_le : a ≤ edgeVariation C J O ω ρ g₂ e := by
    have := key 0 (fun _ => g₁) ⟨fun _ => h₁, hlow, fun i => i.elim0, hrefl g₁⟩
    exact le_trans le_add_self this
  have h1 : edgeVariation C J O ω ρ g₁ e ≤ edgeVariation C J O ω ρ g₂ e - a := by
    refine edgeVariation_le_of_chains fun N f hf => ?_
    exact ENNReal.le_sub_of_add_le_right hne (key N f hf)
  calc edgeVariation C J O ω ρ g₁ e + a ≤ (edgeVariation C J O ω ρ g₂ e - a) + a := by gcongr
    _ = edgeVariation C J O ω ρ g₂ e := tsub_add_cancel_of_le ha_le

theorem varValue_add_le {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    {g₁ g₂ : Ray} (h₁ : g₁ ∈ varFamily C J O ω ρ) (h₂ : g₂ ∈ varFamily C J O ω ρ)
    (hlow : cutLE C J ω 0 (O.Gp ρ ω 0) g₁) (h12 : cutLE C J ω 0 g₁ g₂) :
    varValue C J O ω ρ g₁ + cocDist (cocOf ω g₁) (cocOf ω g₂) ≤ varValue C J O ω ρ g₂ := by
  unfold varValue cocDist
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun e => ?_
  rw [← mul_add]
  exact mul_le_mul_right (edgeVariation_add_le h₁ h₂ hlow h12 e) _

/-- Every element of `𝒯_ρ` is above `G_{ρ+}(0)` in the cut order at the root `0`. -/
theorem cutLE_Gp_of_mem_varFamily {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    (hbase : ∀ x y : Vertex, Coalesce (C.G J.rStar ω x) (C.G J.rStar ω y))
    (hGp : GloballyCoalescent (O.Gp ρ ω)) (hGm : GloballyCoalescent (O.Gm ρ ω))
    (hlt : cutLE C J ω 0 (O.Gp ρ ω 0) (O.Gm ρ ω 0)) {g : Ray} (hg : g ∈ varFamily C J O ω ρ) :
    cutLE C J ω 0 (O.Gp ρ ω 0) g := by
  have hrefl : ∀ g : Ray, Coalesce g g := fun g => ⟨0, 0, fun _ => rfl⟩
  have hroot : ∀ y (a b : Ray), cutLE C J ω y a b ↔ cutLE C J ω 0 a b := fun y a b =>
    PartD.endsLE_congr (hbase y 0) (hrefl a) (hrefl b)
  obtain ⟨-, hg⟩ := hg
  rcases hg with ⟨y, rfl | rfl⟩ | ⟨y, p, -, -, -, hext⟩
  · exact Or.inl (hGp 0 y)
  · exact (PartD.endsLE_congr (hrefl _) (hrefl _) (hGm 0 y)).1 hlt
  · have hmem : g ∈ endInterval C J O ω y ρ := by
      rcases hext with h | h
      · exact h.1.2
      · exact h.1.2
    have h1 := (hroot y _ _).1 hmem.2.1
    exact (PartD.endsLE_congr (hrefl _) (hGp y 0) (hrefl g)).1 h1

end VarParamAux

end AhlbergHoffman.A2.PartF
