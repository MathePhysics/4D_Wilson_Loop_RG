module

public import CoreLean.WilsonLoop.Core.LabelDataOrdersAction
public import CoreLean.WilsonLoop.Core.OldRegionWeight

/-!
# The term of a plaquette of a moved configuration — `cor:moved-plaquette`

A configuration `(e^{ia₀ℋ}U₀)^w` near a field `U₀ ∈ 𝔘_W(α)` has small plaquettes, in the units of
the layers.  So the term of a plaquette in its action is at most `(a₀/a_i)⁴`, `i` the layer of the
base point, for all numbers `α` and sizes of `ℋ` below bounds which depend on `N` and `L` only.
In the proof of `prop:wilson-local-complex` of the Core this is the bound of one term on the whole
polydisc of the averages, which the real slice needs next to the bound at real averages.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsMovedConfig.norm_actionTerm_le`: the bound.

## References

* Core, `cor:moved-plaquette`, `eq:plaquette-regular`, `eq:moved-minimiser`,
  `prop:wilson-local-complex` (Step B, (B0)).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The term of a plaquette of a moved configuration** (Core, `cor:moved-plaquette` with
`eq:plaquette-regular`): let `U₀ ∈ 𝔘_W(α)` with `√𝗇 L²α ≤ 1/512`, and let `U = (e^{ia₀ℋ}U₀)^w`
with `ℋ` and `∇ℋ` of the size `t` in the units of the layers, `Lt ≤ 1/512`.  Then the term of a
plaquette in `W` in the action of `U` is at most `(a₀/a_i)⁴`, `i` the layer of its base point. -/
theorem DomainSeq.IsMovedConfig.norm_actionTerm_le {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq S e he R} {U₀ : GField G S.size} {t s : ℝ} {U : Config N S.size}
    (hm : D.IsMovedConfig U₀ t s U) {W : Finset (Site S.size)} {hG : G.LieInput} {α : ℝ}
    (hα : 0 ≤ α) (hU₀ : SupportField.restrict W U₀ ∈ regularFields D W hG α)
    (hαs : Real.sqrt N * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 512) (ht : S.L * t ≤ 1 / 512)
    {p : Site S.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn W) :
    ‖actionTerm U p.2.1 p.2.2 p.1‖ ≤
      (S.spacing 0 / S.spacing (D.toDomSeq.sc p.1)) ^ 4 := by
  obtain ⟨H, u, hform, hH, hD, -⟩ := hm.exists_form
  obtain rfl := hform.eq_of_univ
  have ht₀ : 0 ≤ t := (mul_nonneg (S.spacing_pos _).le (norm_nonneg _)).trans (hH 0 0)
  have hL : 1 ≤ (S.L : ℝ) := by exact_mod_cast S.L_pos
  have hne := (mem_plaquettesIn.1 hp).1.ne
  have hcor {y : Site S.size} (hy : y ∈ plaqCorners p.1 p.2.1 p.2.2) (σ : Fin 4) :
      S.spacing (D.toDomSeq.sc p.1) * ‖H σ y‖ ≤ 1 / 512 := by
    have h₁ := S.spacing_monotone (D.sc_le_succ_of_mem_plaqCorners hne hy (mem_plaqCorners_self ..))
    rw [S.spacing_succ] at h₁
    calc _ ≤ S.L * S.spacing (D.toDomSeq.sc y) * ‖H σ y‖ := by gcongr
      _ = S.L * (S.spacing (D.toDomSeq.sc y) * ‖H σ y‖) := by ring
      _ ≤ S.L * t := by gcongr; exact hH σ y
      _ ≤ _ := ht
  have hb := mem_plaqCorners_self p.1 p.2.1 p.2.2
  have hg (σ τ : Fin 4) : S.spacing (D.toDomSeq.sc p.1) ^ 2 *
      ‖Dfw ((S.spacing 0 : ℝ) : ℂ) U₀.toConfig σ (H τ) p.1‖ ≤ 1 / 512 :=
    (hD σ τ p.1).trans ((le_mul_of_one_le_left ht₀ hL).trans ht)
  have hP := D.plaqDev_extend_le_of_mem_regularFields_sc hG hα hU₀ U₀ hp
  rw [SupportField.extend_restrict] at hP
  rw [actionTerm_gauge, ← RetainedSmallField.SignedPerm.expMul_eq_moveC]
  exact norm_actionTerm_expMul_le (GField.isGField_toConfig _) (S.spacing_pos 0)
    (S.spacing_monotone (Nat.zero_le _)) (by positivity) hαs hP
    { fst := hcor hb _
      snd := hcor (by simp [plaqCorners]) _
      trd := hcor (by simp [plaqCorners]) _
      fth := hcor hb _
      dfst := hg _ _
      dsnd := hg _ _ }

end CoreLean.WilsonLoop
