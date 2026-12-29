module

public import CoreLean.WilsonLoop.Core.LevelFormOperators
public import CoreLean.WilsonLoop.Core.TowerTranslationFine

/-!
# Agreement of the averaged configurations on two tori

## Main statements

* `ZeroCouplingSetting.levelUnitDataAt_config_agree` gives the same finite range on every
  torus for the dependence of the averaged configuration on the fine configuration.

## Implementation notes

Apply `GridMaps.Mpow_agree` at the centres of the two cells, then read both configurations
on the lattices of the unit forms. The cells may be on different tori of the chain.

## References

Core `lem:average`(ii), `def:unit-form` and Supplement `S-sec:symbols` ("Symbols").
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GridMaps LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m m' j : ℕ}

/-- **Locality of the averaged configurations across tori** (Core `lem:average`(ii),
`def:unit-form`). Agreement on the fine box of radius `radL h j R` below two cell centres
implies agreement on the box of radius `R` around the centres on the unit lattices. -/
theorem levelUnitDataAt_config_agree (hj : j ≤ n) {R : ℕ}
    {U : Config N (P.levelSize n m 0)} {U' : Config N (P.levelSize n m' 0)}
    {a : Site ((P.chainScales n m).cellNum (n + 1))}
    {a' : Site ((P.chainScales n m').cellNum (n + 1))}
    (h : AgreeOn U U' (P.towerTranslationHom n m 0 a) (P.towerTranslationHom n m' 0 a')
      (radL ((L - 1) / 2) j R)) :
    AgreeOn (P.levelUnitDataAt n m j hj U).config (P.levelUnitDataAt n m' j hj U').config
      (P.levelFineSiteHom n m j a) (P.levelFineSiteHom n m' j a') R := by
  have h₁ := hj.trans n.le_succ
  have hA := Mpow_agree (P.chainScales n m).blockRadius (Average.InBall P.r) Average.logU
    U U' j (P.le_chainScales_k m h₁) (P.le_chainScales_k m' h₁)
    (P.towerTranslationHom n m j a) (P.towerTranslationHom n m' j a') R
    (by
      rw [← P.upN_towerTranslationHom h₁ a, ← P.upN_towerTranslationHom h₁ a'] at h
      exact h)
  intro v hv μ
  simp only [levelUnitDataAt, levelUnitData_config, towerConfig, Config.cast_cast,
    Config.cast_rfl, Config.cast_apply_eq, ← P.cast_towerTranslationHom hj, ofs, Site.cast_add,
    Site.cast_cast, Site.cast_rfl, Site.cast_intCast]
  exact hA v hv μ

end CoreLean.WilsonLoop.ZeroCouplingSetting
