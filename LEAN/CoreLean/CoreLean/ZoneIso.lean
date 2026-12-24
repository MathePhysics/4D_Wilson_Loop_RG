module

public import CoreLean.ZoneFull
public import CoreLean.UnitLatticeIVIsoPairs
public import CoreLean.RetainedUnitCircCompare

@[expose] public section

/-! # The isometries of the torus and the minimal sequence of `𝕋`

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(ii): "the action and the sets `𝔘(ε₀)` of the sequence,
all of whose domains are the torus, being invariant under `r`". The transports of the averaging operators under an
isometry `x ↦ Px + t` (`thm:unit-lattice`(iv)(b), `UnitLatticeIVLandau`) need the sequence to be invariant: its
domains, its layers below the level `J`, and its determining points below `J` (`IsoData`). For the minimal sequence of
`𝕋` of the order `j` the domains are `𝕋` up to `j` and empty above (`zone_univ_Ω_eq`), so every isometry which maps
`T^{(j)}` onto itself leaves it invariant (`zone_isoData`).
* `zone_Ω_univ_or_empty`, `zone_isoData`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

theorem zone_Ω_le (i : ℕ) (hi : i ≤ j) : (zoneT S Q univ j hj).Ω i = univ := by
  rw [zone_univ_Ω_eq S Q hj]; show (if i ≤ j then univ else ∅) = univ; simp [hi]

theorem zone_Ω_gt (i : ℕ) (hi : j < i) : (zoneT S Q univ j hj).Ω i = ∅ := by
  rw [zone_univ_Ω_eq S Q hj]; show (if i ≤ j then univ else ∅) = ∅; simp [not_le.2 hi]

/-- **The minimal sequence of `𝕋` is invariant under the isometries which map `T^{(j)}` onto itself.** -/
theorem zone_isoData (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
    (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j) : P.IsoData (zoneT S Q univ j hj) j t where
  le_k := hj
  mem := ht
  dom i z := by
    by_cases hi : i ≤ j
    · rw [zone_Ω_le S Q hj i hi]; simp
    · rw [zone_Ω_gt S Q hj i (not_le.1 hi)]; simp
  lev q hq := by
    by_contra h
    have h1 := hq.2.2.1
    rw [zone_Ω_gt S Q hj _ (not_le.1 h)] at h1
    simp at h1
  levB q hq := by
    by_contra h
    have h1 : q.2 ∈ (zoneT S Q univ j hj).Ω q.1 := hq.2.1.1
    rw [zone_Ω_gt S Q hj _ (not_le.1 h)] at h1
    simp at h1
  empty i hi := zone_Ω_gt S Q hj i hi

/-- Every bond of the level `j` is a bond of the layers of the minimal sequence of `𝕋`. -/
theorem zone_isLayerBond (y : Site (nn (hS S) S.mT S.k j)) (κ : Fin 4) :
    SequenceIndex.IsLayerBond (zoneT S Q univ j hj) (j, levelPoint S j y, κ) := by
  refine ⟨hj, RetainedGauge.levelPoint_mem_lattice S hj y, Or.inl ?_, ?_, ?_⟩
  · show levelPoint S j y ∈ (zoneT S Q univ j hj).Ω j
    rw [zone_Ω_le S Q hj j le_rfl]; trivial
  · show levelPoint S j y ∉ (zoneT S Q univ j hj).Ω (j + 1)
    rw [zone_Ω_gt S Q hj (j + 1) (Nat.lt_succ_self j)]; exact fun h => h
  · show _ ∉ (zoneT S Q univ j hj).Ω (j + 1)
    rw [zone_Ω_gt S Q hj (j + 1) (Nat.lt_succ_self j)]; exact fun h => h

/-- **The averages of the level `j` are transported** at a configuration with the cone conditions at the bonds of the
layers (as `Mpow_config_omega`: every bond of the level `j` is a bond of the layers, `zone_isLayerBond`,
`coneM_of_coneIso`, `Mpow_config_at`). -/
theorem zone_Vq_config (hdims : ∀ l, 4 * hS (zoneT S Q univ j hj) + 2 ≤
      nn (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k l)
    (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
    (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j)
    (W : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)))
    (hc : ∀ c : LBond (zoneT S Q univ j hj), P.ConeIso (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT
      (zoneT S Q univ j hj).k W (fun l => SignedPerm.levelTrans (zoneT S Q univ j hj) l t) c.1.1 c.1.2.2
        (crd (zoneT S Q univ j hj) c.1.1 c.1.2.1))
    (ν : Fin 4) (z : Site (nn (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k j)) :
    RetainedUnit.Vq (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (P.config t W) j ν z =
      P.config (SignedPerm.levelTrans (zoneT S Q univ j hj) j t)
        (RetainedUnit.Vq (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k W j) ν z := by
  obtain ⟨⟨κ, y⟩, hb⟩ : ∃ b, P.bondImg (SignedPerm.levelTrans (zoneT S Q univ j hj) j t) b = (ν, z) :=
    ⟨_, (P.bondEquiv (SignedPerm.levelTrans (zoneT S Q univ j hj) j t)).apply_symm_apply (ν, z)⟩
  have hci := hc ⟨(j, levelPoint (zoneT S Q univ j hj) j y, κ), zone_isLayerBond S Q hj y κ⟩
  have hcrd : crd (zoneT S Q univ j hj) j (levelPoint (zoneT S Q univ j hj) j y) = y := RetainedInteriorStraddling.levelCoordinates (zoneT S Q univ j hj) hj y
  rw [hcrd] at hci
  have hM := P.coneM_of_coneIso (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k hdims j (fun l => SignedPerm.levelTrans (zoneT S Q univ j hj) l t)
    (fun l hl => SignedPerm.up_levelTrans (zoneT S Q univ j hj) hl hj t ht) hj W j le_rfl κ y hci
  rw [hb] at hM
  have key := P.Mpow_config_at (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k hdims j hj (fun l => SignedPerm.levelTrans (zoneT S Q univ j hj) l t)
    (fun l hl => SignedPerm.up_levelTrans (zoneT S Q univ j hj) hl hj t ht) W j le_rfl ν z hM
  rw [SignedPerm.levelTrans_zero (zoneT S Q univ j hj) t] at key
  exact key

/-- The bond `(y, μ)` of the level `j` as a bond of the layers. -/
def zoneBond (y : Site (nn (hS S) S.mT S.k j)) (κ : Fin 4) : LBond (zoneT S Q univ j hj) :=
  ⟨(j, levelPoint S j y, κ), zone_isLayerBond S Q hj y κ⟩

/-- **Every bond of the layers is a bond of the level `j`.** -/
theorem eq_zoneBond (c : LBond (zoneT S Q univ j hj)) :
    c = zoneBond S Q hj (crd (zoneT S Q univ j hj) j c.1.2.1) c.1.2.2 := by
  have hcj : c.1.1 = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := c.property.2.2.2.1
      rw [zone_Ω_le S Q hj (c.1.1 + 1) (by omega)] at h; exact h (mem_univ _)
    · have h := c.property.2.2.1
      rw [zone_Ω_gt S Q hj c.1.1 hgt] at h; rcases h with h | h <;> exact h
  have hy : c.1.2.1 ∈ (zoneT S Q univ j hj).TL j := by
    have h := c.property.2.1
    rw [hcj] at h
    exact h
  apply Subtype.ext
  show c.1 = (j, levelPoint S j (crd (zoneT S Q univ j hj) j c.1.2.1), c.1.2.2)
  rw [show levelPoint S j (crd (zoneT S Q univ j hj) j c.1.2.1) = c.1.2.1 from levelPoint_crd S hj hy]
  exact Prod.ext hcj rfl

/-- **The layer data of the transport**: `V(rW)(rc) = V(W)(c)`, inverted when the direction of `c` is reflected. -/
theorem zone_layerData_config (hdims : ∀ l, 4 * hS (zoneT S Q univ j hj) + 2 ≤
      nn (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k l)
    (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
    (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j)
    (W : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)))
    (hc : ∀ c : LBond (zoneT S Q univ j hj), P.ConeIso (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT
      (zoneT S Q univ j hj).k W (fun l => SignedPerm.levelTrans (zoneT S Q univ j hj) l t) c.1.1 c.1.2.2
        (crd (zoneT S Q univ j hj) c.1.1 c.1.2.1))
    (y : Site (nn (hS S) S.mT S.k j)) (κ : Fin 4) :
    layerData (zoneT S Q univ j hj) (P.config t W)
        (P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) (zoneBond S Q hj y κ)) =
      if P.neg κ then (layerData (zoneT S Q univ j hj) W (zoneBond S Q hj y κ))⁻¹
      else layerData (zoneT S Q univ j hj) W (zoneBond S Q hj y κ) := by
  have hcy : crd (zoneT S Q univ j hj) j (levelPoint S j y) = y :=
    RetainedInteriorStraddling.levelCoordinates (zoneT S Q univ j hj) hj y
  have hb := zone_Vq_config S Q hj hdims P ht W hc
    (P.bondImg (SignedPerm.levelTrans (zoneT S Q univ j hj) j t) (κ, y)).1
    (P.bondImg (SignedPerm.levelTrans (zoneT S Q univ j hj) j t) (κ, y)).2
  show RetainedUnit.Vq (hS (zoneT S Q univ j hj)) _ _ (P.config t W) j
      (P.bondImg (SignedPerm.levelTrans (zoneT S Q univ j hj) j t)
        (κ, crd (zoneT S Q univ j hj) j (levelPoint S j y))).1
      (crd (zoneT S Q univ j hj) j (levelPoint (zoneT S Q univ j hj) j
        (P.bondImg (SignedPerm.levelTrans (zoneT S Q univ j hj) j t)
          (κ, crd (zoneT S Q univ j hj) j (levelPoint S j y))).2)) =
    if P.neg κ then (RetainedUnit.Vq _ _ _ W j κ (crd (zoneT S Q univ j hj) j (levelPoint S j y)))⁻¹
    else RetainedUnit.Vq _ _ _ W j κ (crd (zoneT S Q univ j hj) j (levelPoint S j y))
  rw [hcy, RetainedInteriorStraddling.levelCoordinates (zoneT S Q univ j hj) hj, hb]
  by_cases hf : P.neg κ = true
  · simp only [SignedPerm.bondImg, hf, ↓reduceIte]
    exact P.config_neg _ _ κ y hf
  · simp only [SignedPerm.bondImg, hf, ↓reduceIte, Bool.false_eq_true]
    exact P.config_pos _ _ κ y (by simpa using hf)

end RetainedSmallField
end CoreLean

end
