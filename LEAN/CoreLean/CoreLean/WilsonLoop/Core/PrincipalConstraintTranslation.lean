module

public import CoreLean.WilsonLoop.Core.SequenceTranslation

/-!
# The constraint of the data commutes with the translations of a sequence

The constraint `𝔟(V, V₀)` of data `V` relative to data `V₀` on the bonds of the layers of a
sequence (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:constraint-field`, with the
principal logarithm; upstream's `principalConstraintField`) is
`𝔟(c) = (i a_c)⁻¹ Log(m(c₋)⁻¹ V(c) m(c₊) V₀(c)⁻¹)`, where the factors `m` at the ends of `c` are
group means of the transports of the data of the layer below over the blocks of the ends.  A
translation `θ` of the sequence (`SignedPerm.IsoData` for `idPerm`) moves the bonds of the layers
within their layers (`SignedPerm.lbEquiv`), and the constraint commutes with it: the transports of
the translated data are the translated transports (`RelativeAverage.trans_translate`).  In
particular the constraint `𝔟_Y` of the moved data `e^{iY}V₀` of upstream's background-field theorem
commutes with the translations (`retainedBackgroundConstraint_translate`).

## Main statements

* `CoreLean.RetainedGauge.layerConfig_translate`: the data of a layer, read as a configuration of
  its level, are translated.
* `CoreLean.RetainedGauge.principalConstraintFactor_translate`: the factors at the ends.
* `CoreLean.RetainedGauge.principalConstraintField_translate`: the constraint
  `𝔟(V ∘ θ⁻¹, V₀ ∘ θ⁻¹)(θc) = 𝔟(V, V₀)(c)`.
* `CoreLean.RetainedVariational.retainedBackgroundConstraint_translate`: the constraint of the
  moved data.

## References

* Core, `def:constraint-field`, `thm:background-field`; Supplement `S-lem:top-taylor`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean

open StraightExtension RelativeAverage Lattices SequenceIndex SequenceAverages MultiscaleAverages
  RetainedSmallField SignedPerm

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace RetainedGauge

variable {S : SeqDom} {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : idPerm.IsoData S J t)
include hd

/-- A translation of the sequence acts on the points of the levels `j ≤ J` by `t`. -/
theorem levelPoint_add_levelTrans {j : ℕ} (hj : j ≤ J) (x : Site (nn (hS S) S.mT S.k j)) :
    levelPoint S j (x + levelTrans S j t) = levelPoint S j x + S.ef t := by
  have h := idPerm.levelPoint_iso S hj hd.le_k t hd.mem x
  rwa [idPerm_apply, idPerm_applyT] at h

/-- **The data of a layer, read as a configuration of its level, are translated**: for the data
`V ∘ θ⁻¹` the configuration of the level `j ≤ J` (`layerConfig`) is the translate by `t_j` of that
of `V`. -/
theorem layerConfig_translate (V : LBond S → GLN) {j : ℕ} (hj : j ≤ J) :
    layerConfig S (V ∘ (idPerm.lbEquiv S hd).symm) j =
      translate (layerConfig S V j) (levelTrans S j t) := by
  classical
  have hjk := hj.trans hd.le_k
  funext μ x'
  obtain ⟨x, rfl⟩ : ∃ x, x' = x + levelTrans S j t := ⟨x' - levelTrans S j t, by abel⟩
  have hiff := idPerm.isLB_iso S hj hd.le_k t hd.mem hd.dom (μ, x)
  simp only [idPerm_bondImg] at hiff
  change layerConfig S (V ∘ (idPerm.lbEquiv S hd).symm) j μ (x + levelTrans S j t) =
    layerConfig S V j μ (x + levelTrans S j t - levelTrans S j t)
  rw [add_sub_cancel_right]
  unfold layerConfig
  dsimp only
  split_ifs with h1 h2 h2
  · change V ((idPerm.lbEquiv S hd).symm (⟨_, h1⟩ : LBond S)) = V (⟨_, h2⟩ : LBond S)
    congr 1
    refine (Equiv.symm_apply_eq (idPerm.lbEquiv S hd)).2 (Subtype.ext ?_)
    change (j, levelPoint S j (x + levelTrans S j t), μ) =
      (j, levelPoint S j ((idPerm.bondImg (levelTrans S j t)
        (μ, crd S j (levelPoint S j x))).2), (idPerm.bondImg (levelTrans S j t)
          (μ, crd S j (levelPoint S j x))).1)
    rw [idPerm_bondImg, RetainedInteriorStraddling.levelCoordinates S hjk]
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

/-- **The factors of the constraint at the ends are translated**: at the level `n + 1 ≤ J`, the
factor of the data `V ∘ θ⁻¹` relative to `V₀ ∘ θ⁻¹` at the translate `y + t` of a point `y` of the
level is that of `V` relative to `V₀` at `y` (`layerConfig_translate`, `trans_translate`). -/
theorem principalConstraintFactor_translate (V₀ V : LBond S → GLN) {n : ℕ} (hn : n + 1 ≤ J)
    (x : Site (nn (hS S) S.mT S.k (n + 1))) :
    principalConstraintFactor S (V₀ ∘ (idPerm.lbEquiv S hd).symm)
        (V ∘ (idPerm.lbEquiv S hd).symm) (n + 1) (levelPoint S (n + 1) x + S.ef t) =
      principalConstraintFactor S V₀ V (n + 1) (levelPoint S (n + 1) x) := by
  classical
  have hk := hn.trans hd.le_k
  rw [← levelPoint_add_levelTrans hd hn]
  have hΩ := idPerm.levelPoint_iso_mem S hn hd.le_k t hd.mem hd.dom (n + 1) x
  rw [idPerm_apply] at hΩ
  have hup : up (hS S) S.mT S.k n (x + levelTrans S (n + 1) t) =
      up (hS S) S.mT S.k n x + levelTrans S n t := by
    rw [LevelsBridge.up_add _ _ _ _ (by omega), up_levelTrans_of_isoData hd (by omega)]
  simp only [principalConstraintFactor, hΩ, RetainedInteriorStraddling.levelCoordinates S hk, hup,
    blockTransport, layerConfig_translate hd _ (by omega : n ≤ J), trans_translate]

/-- **The constraint commutes with the translations of the sequence** (Core
`def:constraint-field`, with the principal logarithm): `𝔟(V ∘ θ⁻¹, V₀ ∘ θ⁻¹)(θc) = 𝔟(V, V₀)(c)`
at every bond `c` of the layers. -/
theorem principalConstraintField_translate (V V₀ : LBond S → GLN) (c : LBond S) :
    principalConstraintField S (V ∘ (idPerm.lbEquiv S hd).symm) (V₀ ∘ (idPerm.lbEquiv S hd).symm)
        (idPerm.lbEquiv S hd c) = principalConstraintField S V V₀ c := by
  obtain ⟨hμ, hy⟩ := lbEquiv_idPerm_coords hd c
  have hj : c.1.1 ≤ J := hd.lev _ c.2
  have hjk := hj.trans hd.le_k
  have hy0 : c.1.2.1 = levelPoint S c.1.1 (crd S c.1.1 c.1.2.1) :=
    (levelPoint_crd S hjk c.2.2.1).symm
  -- the ends of the image of `c` are the translates of those of `c`
  have hlow : (idPerm.lbEquiv S hd c).1.2.1 =
      levelPoint S c.1.1 (crd S c.1.1 c.1.2.1) + S.ef t := by
    rw [← levelPoint_add_levelTrans hd hj, ← hy]
    exact (levelPoint_crd S hjk (idPerm.lbEquiv S hd c).2.2.1).symm
  have hend : ∀ (y : Tor (ellT S.L S.mT)) μ, S.bend c.1.1 y μ = y + SequenceIndex.step S c.1.1 μ :=
    fun y μ ↦ SFBounds.bend_eq_step S _ y μ
  have hup : S.bend c.1.1 c.1.2.1 c.1.2.2 =
      levelPoint S c.1.1 (crd S c.1.1 c.1.2.1 + unit _ c.1.2.2) := by
    rw [hend, RetainedInteriorStraddling.levelPoint_step S hjk, ← hy0]
  have hupT : S.bend c.1.1 (idPerm.lbEquiv S hd c).1.2.1 (idPerm.lbEquiv S hd c).1.2.2 =
      levelPoint S c.1.1 (crd S c.1.1 c.1.2.1 + unit _ c.1.2.2) + S.ef t := by
    rw [hend, hμ, hlow, RetainedInteriorStraddling.levelPoint_step S hjk, add_right_comm]
  -- the factors at the ends
  have hfac : ∀ x : Site (nn (hS S) S.mT S.k c.1.1),
      principalConstraintFactor S (V₀ ∘ (idPerm.lbEquiv S hd).symm)
          (V ∘ (idPerm.lbEquiv S hd).symm) c.1.1 (levelPoint S c.1.1 x + S.ef t) =
        principalConstraintFactor S V₀ V c.1.1 (levelPoint S c.1.1 x) := by
    obtain ⟨⟨j, y, μ⟩, hc⟩ := c
    cases j with
    | zero => intro x; rfl
    | succ n => exact principalConstraintFactor_translate hd V₀ V hj
  simp only [principalConstraintField, constraintQuotientWithFactor, Function.comp_apply,
    Equiv.symm_apply_apply]
  change (Complex.I * (c.ac : ℂ))⁻¹ • _ = _
  rw [show (idPerm.lbEquiv S hd c).scale = c.1.1 from rfl, show c.scale = c.1.1 from rfl, hupT,
    hlow, hfac, hfac, hup, ← hy0]

end RetainedGauge

namespace RetainedVariational

variable {S : SeqDom} {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : idPerm.IsoData S J t)

/-- **The constraint `𝔟_Y` of the moved data commutes with the translations of the sequence**
(Core `thm:background-field`): for the rows `Y ∘ θ⁻¹` and the data `V₀ ∘ θ⁻¹`, the constraint at
`θc` is that of `Y` and `V₀` at `c`. -/
theorem retainedBackgroundConstraint_translate (V₀ : LBond S → GLN) (Y : LBond S → Mat)
    (c : LBond S) :
    retainedBackgroundConstraint (V₀ ∘ (idPerm.lbEquiv S hd).symm)
        (Y ∘ (idPerm.lbEquiv S hd).symm) (idPerm.lbEquiv S hd c) =
      retainedBackgroundConstraint V₀ Y c :=
  RetainedGauge.principalConstraintField_translate hd (retainedBackgroundMovedData V₀ Y) V₀ c

end RetainedVariational

end CoreLean
