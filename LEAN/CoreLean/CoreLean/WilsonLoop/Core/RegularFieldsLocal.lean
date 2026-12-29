module

public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.StepWordExpansion

/-!
# The regular fields are a local notion

The set `𝔘_W(α)` of the regular fields on a set `W` of fine sites (Core, `def:regular-fields`(i),
`def:support`(i)) asks a bound of every plaquette of `W ∩ Ω_j` and of the current at every inner
bond of `W` in `Ω_j`.  Each of these bounds reads the field on the bonds between the neighbours of
one site.  So a field which is glued from several fields is regular, if next to every site it agrees
with a regular field, for a sequence whose domains contain there those of the given one.  The Core
uses this for the configurations of the chain at the surface `∂𝒲₂`: `prop:chain-regular` (the step
"The hypothesis (H3)"), `lem:inner-regular` and `lem:glued-admissible`(i).

## Main statements

* `restrict_mem_regularFields_of_local`: regularity from regularity next to every site.

## References

* Core, `def:regular-fields`(i), `def:support`(i), `lem:glued-admissible`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Blocks

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  {D : DomainSeq S e he R} {W : Finset (Site S.size)} {hG : G.LieInput} {α : ℝ}

/-- **A field which is regular next to every site is regular** (Core, `def:regular-fields`(i); the
proof of `lem:glued-admissible`(i)): let `F` agree on the bonds of `W` between the neighbours of
every site `x ∈ W` with a gauge field `F'` in the set `𝔘_{W'}(α)` of a sequence `D'`, which may both
depend on `x`, such that these neighbours lie in `W'`, and in a domain of `D'` if they lie in the
domain of `D` with the same index.  Then `F` lies in the set `𝔘_W(α)` of `D`. -/
theorem restrict_mem_regularFields_of_local {F : GField G S.size}
    (h : ∀ x ∈ W, ∃ (e' R' : ℕ) (he' : e' ≤ S.mT) (D' : DomainSeq S e' he' R')
      (W' : Finset (Site S.size)) (F' : GField G S.size),
        SupportField.restrict W' F' ∈ regularFields D' W' hG α ∧
        EqOnBondsIn (siteNbhd {x} 1 ∩ W) F.toConfig F'.toConfig ∧
        ∀ y ∈ siteNbhd {x} 1 ∩ W, y ∈ W' ∧ ∀ j, y ∈ D.Ω j → y ∈ D'.Ω j) :
    SupportField.restrict W F ∈ regularFields D W hG α := by
  refine (restrict_mem_regularFields_iff _).2 ⟨fun j hj p hp ↦ ?_, fun j hj b hb hbj ↦ ?_⟩
  · obtain ⟨hlt, hpΩ⟩ := mem_plaquettesIn.1 hp
    obtain ⟨e', R', he', D', W', F', hF', heq, hsub⟩ :=
      h p.1 (mem_inter.1 (hpΩ (mem_plaqCorners_self _ _ _))).1
    have hpX : plaqCorners p.1 p.2.1 p.2.2 ⊆ siteNbhd {p.1} 1 ∩ W :=
      subset_inter (plaqCorners_subset_siteNbhd hlt.ne (mem_singleton_self _)
        (mem_plaqCorners_self _ _ _)) (hpΩ.trans inter_subset_left)
    rw [plaqDev_congr (heq.mono hpX)]
    exact ((restrict_mem_regularFields_iff _).1 hF').1 j hj p (mem_plaquettesIn.2
      ⟨hlt, fun y hy ↦ mem_inter.2 ⟨(hsub y (hpX hy)).1,
        (hsub y (hpX hy)).2 j (mem_inter.1 (hpΩ hy)).2⟩⟩)
  · obtain ⟨hbW, -⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hb)
    obtain ⟨e', R', he', D', W', F', hF', heq, hsub⟩ := h b.2 hbW
    have hbX : b ∈ innerBondsIn (siteNbhd {b.2} 1 ∩ W) := by
      have hbX := mk_mem_innerBondsIn_siteNbhd (mem_singleton_self b.2) b.1
      exact mem_innerBondsIn.2 fun ν hν ↦
        ⟨subset_inter (mem_innerBondsIn.1 hbX ν hν).1 (mem_innerBondsIn.1 hb ν hν).1,
          subset_inter (mem_innerBondsIn.1 hbX ν hν).2 (mem_innerBondsIn.1 hb ν hν).2⟩
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hbX)
    obtain ⟨hj₁, hj₂⟩ := mem_bondsIn.1 hbj
    rw [current_congr_of_eqOnBondsIn _ _ heq hbX]
    exact ((restrict_mem_regularFields_iff _).1 hF').2 j hj b
      (innerBondsIn_mono (fun y hy ↦ (hsub y hy).1) hbX)
      (mem_bondsIn.2 ⟨(hsub _ h₁).2 j hj₁, (hsub _ h₂).2 j hj₂⟩)

end CoreLean.WilsonLoop
