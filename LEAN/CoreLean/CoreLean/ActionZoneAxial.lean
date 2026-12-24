module

public import CoreLean.ActionAxialData
public import CoreLean.ZoneFull
public import CoreLean.RetainedAdmissibleIdentity

@[expose] public section

/-! # The axial gauge of the minimal sequence of the torus

For the minimal sequence of `𝕋` of the order `j` (`zoneT S Q univ j`), `Ω₁ = ⋯ = Ω_j = 𝕋` and `Ω_{j+1} = ∅`, so the
determining set consists of the points `(j, y)`, `y ∈ T^{(j)}` (`zone_detSet`), whose blocks `B^j(y)` cover the
torus (`cells_cover`). A configuration in the axial gauge of `id` (`InAxialGauge … .mean id V`) therefore has trivial
transports at every block of every level below `j` (`zone_axial_trans`): the hypothesis of `Mpow_moveC_axial`.
* `zone_detSet`, `T_le`, `zone_axial_trans`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

lemma zone_detSet (y₀ : Tor (ellT S.L S.mT)) (hy : y₀ ∈ (zoneT S Q univ j hj).TL j) :
    ((j, y₀) : ℕ × Tor (ellT S.L S.mT)) ∈ (zoneT S Q univ j hj).detSet := by
  refine ⟨hj, ?_⟩
  unfold SeqDom.Γ
  rw [zone_univ_Ω_eq, zone_univ_Ω_eq]
  simp only [fullSeq, le_refl, ite_true]
  refine ⟨⟨Set.mem_univ _, hy⟩, fun h => ?_⟩
  have hjj : ¬ j + 1 ≤ j := by omega
  simp only [hjj, ↓reduceIte] at h
  exact h

lemma T_le {L k m : ℕ} {l j : ℕ} (h : l ≤ j) : T L k m j ⊆ T L k m l := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (T_subset n).trans ih

/-- **The transports of a configuration in the axial gauge of `id`** (see the module documentation). -/
theorem zone_axial_trans (V : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)))
    (hV : InAxialGauge (zoneT S Q univ j hj) .mean oneC V) :
    ∀ l < j, ∀ (z : Site (nn (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (l + 1)))
      (x : BlockPaths.Pts (hS (zoneT S Q univ j hj))),
      trans (Mpow (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (fun _ => True)
        (fun W => LogM (W : Mat)) V l)
        (up (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k l z)
        (hS (zoneT S Q univ j hj)) x = 1 := by
  intro l hl z x
  have hjT : j ≤ (zoneT S Q univ j hj).k := hj
  obtain ⟨y₀, hy₀, hp⟩ := cells_cover (p := ellT (zoneT S Q univ j hj).L (zoneT S Q univ j hj).mT)
    (Lattices.sp_pos (k := (zoneT S Q univ j hj).k) (zoneT S Q univ j hj).Lpos j)
    (levelPoint (zoneT S Q univ j hj) (l + 1) z)
  have hdet := zone_detSet S Q hj y₀ hy₀
  have hmem : levelPoint (zoneT S Q univ j hj) (l + 1) z ∈ (zoneT S Q univ j hj).Δy (j, y₀) := by
    refine ⟨hp, ?_⟩
    rw [Nat.sub_self]
    exact T_le (Nat.zero_le _) (levelPoint_mem_lattice (zoneT S Q univ j hj) (by omega) z)
  have h := hV ⟨(j, y₀), hdet⟩ l hl z hmem x
  have h' : trans (Mpow (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (fun _ => True)
      (fun W => LogM (W : Mat)) V l)
      (up (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k l z) (hS (zoneT S Q univ j hj)) x =
      trans (Mpow (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (fun _ => True)
      (fun W => LogM (W : Mat)) oneC l)
      (up (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k l z) (hS (zoneT S Q univ j hj)) x :=
    h
  rw [h', LevelsBridge.mpow_oneC]
  have h2 := trans_oneC_zero (N := N) (up (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k l z)
    (hS (zoneT S Q univ j hj)) x
  rwa [RelativeAverage.moveC_zero] at h2

end RetainedSmallField
end CoreLean

end
