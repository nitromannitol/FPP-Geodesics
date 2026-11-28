/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Edge
public import AhlbergHoffman.A2.Core.Wedge

/-!
# A recomputed cylinder extremum uses the decreased edge

Step of the one-sided root transfer. A new avoiding ray was an old ray. Old and new
minimality would place it on opposite sides of the old extremum. Asymmetry
forces equality, contradicting avoidance. The relation is a parameter, so
the same result applies with either orientation of the end order.
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Transfer

theorem mem_rays_of_update_avoids {ω : Config} {e : Edge} {s : NNReal}
    (hs : s ≤ ω e) {v : ℤ × ℤ} {a : ℕ → ℤ × ℤ}
    (ha : a ∈ rays (Function.update ω e s) v)
    (havoid : ∀ l, s(a l, a (l + 1)) ≠ (e : Sym2 (ℤ × ℤ))) : a ∈ rays ω v := by
  apply R418.Trap.mem_rays_raise (ω := Function.update ω e s) (ω' := ω)
    (e := e) _ (fun f hf => (Function.update_of_ne hf s ω).symm) ha havoid
  intro f
  by_cases hf : f = e
  · subst f
    simpa only [Function.update_self] using hs
  · rw [Function.update_of_ne hf]

theorem extremum_after_update_uses_edge {ω : Config} (hω : IsMetricConfig ω)
    {e : Edge} {s : NNReal} (hs : s ≤ ω e) {v : ℤ × ℤ}
    {h a : ℕ → ℤ × ℤ} {m i : ℕ} (hh : h ∈ rays ω v)
    (he : s(h i, h (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    (ha : a ∈ rays (Function.update ω e s) v) (hah : AgreeUpTo a h m)
    (lt : (ℕ → ℤ × ℤ) → (ℕ → ℤ × ℤ) → Prop)
    (hlt : ∀ a b, lt a b → ¬ lt b a)
    (hmin : ∀ b ∈ rays ω v, AgreeUpTo b h m → b = h ∨ lt h b)
    (hamin : ∀ b ∈ rays (Function.update ω e s) v, AgreeUpTo b a m → b = a ∨ lt a b) :
    (a = h ∨ lt a h) ∧ ∃ l, s(a l, a (l + 1)) = (e : Sym2 (ℤ × ℤ)) := by
  have hh' := mem_rays_update_of_edge hω hs hh he
  have hlower : a = h ∨ lt a h := by
    rcases hamin h hh' (fun k hk => (hah k hk).symm) with heq | hlt
    · exact Or.inl heq.symm
    · exact Or.inr hlt
  refine ⟨hlower, ?_⟩
  by_contra hnone
  have havoid : ∀ l, s(a l, a (l + 1)) ≠ (e : Sym2 (ℤ × ℤ)) := by
    intro l heq
    exact hnone ⟨l, heq⟩
  have haold := mem_rays_of_update_avoids hs ha havoid
  rcases hmin a haold hah with heq | habove
  · subst a
    exact havoid i he
  rcases hlower with heq | hbelow
  · subst a
    exact havoid i he
  · exact hlt _ _ habove hbelow

/-- On metric outputs, use of `e` forces agreement with the old ray through
the forward endpoint of `e`, since both rays start at the same root. -/
theorem agreeUpTo_of_update_uses_edge {ω : Config} (hω : IsMetricConfig ω)
    {e : Edge} {s : NNReal} (hs : s ≤ ω e)
    (hω' : IsMetricConfig (Function.update ω e s)) {v : ℤ × ℤ}
    {h a : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v) (ha : a ∈ rays (Function.update ω e s) v)
    {i : ℕ} (he : s(h i, h (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    (huse : ∃ l, s(a l, a (l + 1)) = (e : Sym2 (ℤ × ℤ))) : AgreeUpTo a h (i + 1) := by
  have hh' := mem_rays_update_of_edge hω hs hh he
  obtain ⟨l, hl⟩ := huse
  have heq := Sym2.eq_iff.1 (hl.trans he.symm)
  rcases heq with ⟨-, h2⟩ | ⟨h1, -⟩
  · obtain ⟨hlen, hagree⟩ := Glue.treeLike_of_mem_rays hω'.2.2 ha hh' (l + 1) (i + 1) h2
    exact fun k hk => hagree k (by omega)
  · obtain ⟨hlen, hagree⟩ := Glue.treeLike_of_mem_rays hω'.2.2 ha hh' l (i + 1) h1
    exact fun k hk => hagree k (by omega)

end AhlbergHoffman.A2.PartB.Transfer
