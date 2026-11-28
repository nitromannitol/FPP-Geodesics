/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NoExtremal.WlogIntPlus2Rotation
public import AhlbergHoffman.A2.PartF.Route.NoExtremal.WlogIntPlus2Reflection

/-!
# Cardinalities of transported end sets

Vertex involutions induce involutions
on coalescence classes. The integer site index is reversed in both cases.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace NoExtremalAux

/-- Every vertex map induces a map of global coalescence classes. -/
def mapGlobalEnd (f : Vertex → Vertex) : Quot Coalesce → Quot Coalesce :=
  Quot.map (fun g : Ray => fun n => f (g n)) (by
    rintro g h ⟨i, j, hij⟩
    exact ⟨i, j, fun k => congrArg f (hij k)⟩)

/-- A vertex involution induces an involution on global ends. -/
theorem mapGlobalEnd_involutive {f : Vertex → Vertex} (hf : Function.Involutive f) :
    Function.Involutive (mapGlobalEnd f) := by
  intro e
  induction e using Quot.inductionOn with
  | h g =>
    change globalEnd (fun n => f (f (g n))) = globalEnd g
    congr 1
    funext n
    exact hf _

/-- Reverse the site indices and apply an involution to both arm families. -/
theorem encard_ends_of_involution {f : Vertex → Vertex} (hf : Function.Involutive f)
    (a a' g g' : ℤ → Ray)
    (ha : ∀ m, a' m = fun n => f (a (-m) n))
    (hg : ∀ m, g' m = fun n => f (g (-m) n)) :
    ({e | ∃ m, a' m = g' m ∧ e = globalEnd (g' m)} : Set (Quot Coalesce)).encard =
      ({e | ∃ m, a m = g m ∧ e = globalEnd (g m)} : Set (Quot Coalesce)).encard := by
  have hinj : Function.Injective (fun g : Ray => fun n => f (g n)) := by
    intro g h he
    funext n
    exact hf.injective (congrFun he n)
  have hs (m : ℤ) : a' m = g' m ↔ a (-m) = g (-m) := by
    rw [ha m, hg m, hinj.eq_iff]
  have hset : {e | ∃ m, a' m = g' m ∧ e = globalEnd (g' m)} =
      mapGlobalEnd f '' {e | ∃ m, a m = g m ∧ e = globalEnd (g m)} := by
    ext e
    constructor
    · rintro ⟨m, hm, rfl⟩
      refine ⟨globalEnd (g (-m)), ⟨-m, (hs m).mp hm, rfl⟩, ?_⟩
      rw [hg m]
      rfl
    · rintro ⟨e, ⟨m, hm, rfl⟩, rfl⟩
      refine ⟨-m, (hs (-m)).mpr (by simpa only [neg_neg] using hm), ?_⟩
      rw [hg (-m), neg_neg]
      rfl
  rw [hset]
  exact (mapGlobalEnd_involutive hf).injective.encard_image _

end NoExtremalAux
open NoExtremalAux

/-- A half turn exchanges the forward and backward end sets. -/
theorem Route.F564 (hF563 : Stmt.F563) (hF511 : Stmt.F511) : Stmt.F564 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ X hX R hR q₀ hq₀
    ι hι C' hG hB O' hGp hGm hBp hBm hGnp hGnm hBnp hBnm X' hX' R' hR' hXe hRe q₀' hqe
  subst q₀'
  have hmp := halfTurn_preserving hP hι
  have hC' := isCanon_halfTurn_of_eq P hP hC hι hG hB
  have hext := (hF563 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀
    ι hι C' hG hB O' hGp hGm hBp hBm hGnp hGnm hBnp hBnm hX' hR' hXe hRe).1
  filter_upwards [hext, hXe, hF511 P hP hμ hQ hC' hJ hc H₀ hH₀ hX' hR',
    hmp.quasiMeasurePreserving.ae (hF511 P hP hμ hQ hC hJ hc H₀ hH₀ hX hR)]
    with ω he hx hi' hi ρ hz σ
  have hp := palmExt_subset_palmSpace hz
  have hp₀ := palmExt_subset_palmSpace ((he ρ).mp hz)
  have hqm (m j : ℤ) :
      palmBigeo X' R' (fun z n => -(q₀ (ι z.1, z.2) (-n))) m (ω, ρ) j =
        -(palmBigeo X R q₀ (-m) (ι ω, ρ) (-j)) := by
    unfold palmBigeo
    rw [hi' ρ hp m, hi ρ hp₀ (-m)]
    dsimp only
    rw [hx ρ hp m, halfTurn_latticeShift hι, neg_add]
  constructor
  · apply encard_ends_of_involution (fun v : Vertex => neg_neg v)
      (fun m n => palmBigeo X R q₀ m (ι ω, ρ) (-(n : ℤ)))
      (fun m n => palmBigeo X' R' (fun z n => -(q₀ (ι z.1, z.2) (-n))) m (ω, ρ) n)
      (fun m => oneSidedNegRay O σ ρ (ι ω) (X (ι ω) ρ m))
      (fun m => oneSidedRay O' σ ρ ω (X' ω ρ m))
    · intro m
      funext n
      exact hqm m n
    · intro m
      cases σ <;> simp only [oneSidedRay, oneSidedNegRay, Bool.cond_false,
        Bool.cond_true, hGp, hGm, hx ρ hp m, neg_neg]
  · apply encard_ends_of_involution (fun v : Vertex => neg_neg v)
      (fun m n => palmBigeo X R q₀ m (ι ω, ρ) n)
      (fun m n => palmBigeo X' R' (fun z n => -(q₀ (ι z.1, z.2) (-n))) m (ω, ρ) (-(n : ℤ)))
      (fun m => oneSidedRay O σ ρ (ι ω) (X (ι ω) ρ m))
      (fun m => oneSidedNegRay O' σ ρ ω (X' ω ρ m))
    · intro m
      funext n
      simpa only [neg_neg] using hqm m (-(n : ℤ))
    · intro m
      cases σ <;> simp only [oneSidedRay, oneSidedNegRay, Bool.cond_false,
        Bool.cond_true, hGnp, hGnm, hx ρ hp m, neg_neg]

/-- Reflection exchanges the two signs in each end set. -/
theorem Route.F570 (hF569 : Stmt.F569) (hF511 : Stmt.F511)
    (hF602 : Stmt.F602) : Stmt.F570 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ X hX R hR q₀ hq₀
    Hv hHv Hr hHr Hc hHc Hs hHs J' hJl hJr C' hG hB O'
    hGp hGm hBp hBm hGnp hGnm hBnp hBnm X' hX' R' hR' hXe hRe q₀' hqe
  subst q₀'
  obtain ⟨hv, hr, he⟩ := TwoSidedAux.reflData_eq hHv hHr hHc
  have hmp : MeasurePreserving Hc P P := by
    rw [he]
    exact TwoSidedAux.measurePreserving_configMap_gridHRefl hP
  obtain ⟨J₂, C₂, O₂, hl₂, hr₂, hg₂, hb₂, _, _, _, _, _, _, _, _, hj₂, hc₂, _⟩ :=
    hF602 P hP hμ hQ hC hJ hO Hv hHv Hr hHr Hc hHc Hs hHs
  have hjEq : J₂ = J' := by
    cases J₂ with
    | mk l r =>
      cases J' with
      | mk l' r' =>
        have hl : l = l' := hl₂.trans hJl.symm
        have hr : r = r' := hr₂.trans hJr.symm
        cases hl
        cases hr
        rfl
  have hcEq : C₂ = C' := by
    cases C₂ with
    | mk G B =>
      cases C' with
      | mk G' B' =>
        have hg : G = G' := funext fun r => funext fun ω => funext fun x =>
          (hg₂ r ω x).trans (hG r ω x).symm
        have hb : B = B' := funext fun r => funext fun ω => funext fun x => funext fun y =>
          (hb₂ r ω x y).trans (hB r ω x y).symm
        cases hg
        cases hb
        rfl
  have hJ' : IsChart P μ Q J' := hjEq ▸ hj₂
  have hC' : IsCanon P C' := hcEq ▸ hc₂
  have hshift (ω : Config) (v : Vertex) :
      Hc (latticeShift (Hv v) ω) = latticeShift v (Hc ω) := by
    rw [he, hv, PartA.configMap_latticeShift _ TwoSidedAux.gridHRefl_add,
      TwoSidedAux.gridHRefl_symm_eq, TwoSidedAux.gridHRefl_gridHRefl]
  have hext := (hF569 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀
    Hv hHv Hr hHr Hc hHc Hs hHs J' hJl hJr C' hG hB O'
    hGp hGm hBp hBm hGnp hGnm hBnp hBnm hX' hR' hXe hRe).1
  filter_upwards [hext, hXe, hF511 P hP hμ hQ hC' hJ' hc H₀ hH₀ hX' hR',
    hmp.quasiMeasurePreserving.ae (hF511 P hP hμ hQ hC hJ hc H₀ hH₀ hX hR)]
    with ω hext hx hi' hi ρ hz σ
  have hp := palmExt_subset_palmSpace hz
  have hp₀ := palmExt_subset_palmSpace ((hext ρ).mp hz)
  have hf : Function.Involutive Hv := by
    intro v
    simp only [hv, TwoSidedAux.gridHRefl_gridHRefl]
  have hqm (m j : ℤ) :
      palmBigeo X' R' (fun z n => Hv (q₀ (Hc z.1, Hs z.2) n)) m (ω, ρ) j =
        Hv (palmBigeo X R q₀ (-m) (Hc ω, Hs ρ) j) := by
    unfold palmBigeo
    rw [hi' ρ hp m, hi (Hs ρ) hp₀ (-m)]
    dsimp only
    rw [hx ρ hp m, hshift, hv, TwoSidedAux.gridHRefl_add]
  constructor
  · apply encard_ends_of_involution hf
      (fun m n => palmBigeo X R q₀ m (Hc ω, Hs ρ) n)
      (fun m n => palmBigeo X' R' (fun z n => Hv (q₀ (Hc z.1, Hs z.2) n)) m (ω, ρ) n)
      (fun m => oneSidedRay O (!σ) (Hs ρ) (Hc ω) (X (Hc ω) (Hs ρ) m))
      (fun m => oneSidedRay O' σ ρ ω (X' ω ρ m))
    · intro m
      funext n
      exact hqm m n
    · intro m
      cases σ <;> simp only [oneSidedRay, Bool.not_false, Bool.not_true, Bool.cond_false,
        Bool.cond_true, hGp, hGm, hx ρ hp m, hf (X (Hc ω) (Hs ρ) (-m))]
      all_goals funext n; exact hHr _ n
  · apply encard_ends_of_involution hf
      (fun m n => palmBigeo X R q₀ m (Hc ω, Hs ρ) (-(n : ℤ)))
      (fun m n => palmBigeo X' R' (fun z n => Hv (q₀ (Hc z.1, Hs z.2) n)) m (ω, ρ) (-(n : ℤ)))
      (fun m => oneSidedNegRay O (!σ) (Hs ρ) (Hc ω) (X (Hc ω) (Hs ρ) m))
      (fun m => oneSidedNegRay O' σ ρ ω (X' ω ρ m))
    · intro m
      funext n
      exact hqm m (-(n : ℤ))
    · intro m
      cases σ <;> simp only [oneSidedNegRay, Bool.not_false, Bool.not_true, Bool.cond_false,
        Bool.cond_true, hGnp, hGnm, hx ρ hp m, hf (X (Hc ω) (Hs ρ) (-m))]
      all_goals funext n; exact hHr _ n

end AhlbergHoffman.A2.PartF
