module

public import CoreLean.RetainedDataExtension
public import CoreLean.RetainedUnitCircSum
public import CoreLean.BlockFormBumpEntries
public import CoreLean.BlockFormBumpSameScale
public import CoreLean.RetainedInteriorAveragesStep
public import CoreLean.GridDG17
public import CoreLean.WalkConstrLocal
public import CoreLean.RetainedSupportRestriction

@[expose] public section

/-!
# A critical field is critical for the sequence cut off at a lower scale

Core, `lem:layer-gauge-condition` and the proof of `lem:gauge-margin`: the current of a critical configuration at a bond of `Ω_l` is bounded with the constant `α_l` of this scale,
although the constants of the larger scales are larger. The bound on the current (`retained_critical_current`) has one constant for all scales of the sequence. It gives the bound
with `α_m` if it is applied to the sequence cut off at `m`, whose layer `m` is the whole of `Ω_m`. The field is critical for this sequence: a form whose averages of the scale `m`
vanish at the bonds of `Ω_m` has vanishing averages at all bonds of the higher layers, since an average of a scale `i > m` is formed from the averages of the scale `m` in the cone of
its bond, which lies in `Ω_{i-1} ⊂ Ω_m`.

* `coneB_ups`: the cone of a bond of the level `j` contains the bond at its first end.
* `Qcomp_eq_zero_of_cone`: the averages of a higher scale vanish if those of the scale `m` in the cone do.
* `Qseq_eq_zero_of_truncate`, `supportedCriticalField_truncate`.
-/

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RelativeAverage BlockFormDirichlet LayerBump SFLocality RetainedVariational LocalLevels
  SFBounds AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

/-- **The cone of a bond of the level `j` contains the fine bond at its first end** in the same direction. -/
theorem coneB_ups {h m k : ℕ} (hh : 1 ≤ h) {P : Fin 4 → Site (nn h m k 0) → Prop} :
    ∀ j ≤ k, (∀ l < j, 4 * h + 4 ≤ nn h m k l) → ∀ κ y, ConeB h m k P j κ y → P κ (SFCov.ups h m k j y)
  | 0, _, _, _, _, hy => hy
  | j + 1, hj, hn, κ, y, hy => by
      refine coneB_ups hh j (by omega) (fun l hl => hn l (by omega)) κ (up h m k j y) (hy κ _ ⟨Or.inl ?_, Or.inl ?_⟩)
      all_goals
        have h4 := hn j (Nat.lt_succ_self j)
        have hr0 : rep (up h m k j y) h (up h m k j y) = 0 := by
          have := rep_ofs (up h m k j y) h (v := 0) (fun σ => by simp only [Pi.zero_apply]; omega)
          rwa [ofs_zero] at this
      · intro σ
        rw [hr0, Pi.zero_apply]
        omega
      · have e : up h m k j y + unit _ κ = ofs (up h m k j y) (Pi.single κ 1) := by
          rw [AverageHolo.ofs_single, one_smul]
        have hb : ∀ σ, (0 : ℤ) ≤ (Pi.single κ 1 : Fin 4 → ℤ) σ ∧ (Pi.single κ 1 : Fin 4 → ℤ) σ ≤ 1 := fun σ => by
          by_cases hσ : σ = κ
          · subst hσ; simp
          · simp [Pi.single_eq_of_ne hσ]
        intro σ
        rw [e, rep_ofs (up h m k j y) h fun σ => ⟨by have := (hb σ).1; omega, by have := (hb σ).2; omega⟩]
        exact ⟨by have := (hb σ).1; omega, by have := (hb σ).2; omega⟩

/-- **The averages of a scale `i ≥ m` vanish at a bond if those of the scale `m` vanish in its cone.** -/
theorem Qcomp_eq_zero_of_cone {h m₀ k : ℕ} {P : Fin 4 → Site (nn h m₀ k 0) → Prop} (U : Config N (nn h m₀ k 0)) (A : Form1 N (nn h m₀ k 0)) {m : ℕ}
    (hA : ∀ κ y, ConeB h m₀ k P m κ y → Qcomp h m₀ k (fun _ => True) logUnit U m A κ y = 0) :
    ∀ d, (∀ l < m + d, 4 * h + 4 ≤ nn h m₀ k l) → ∀ κ y, ConeB h m₀ k P (m + d) κ y → Qcomp h m₀ k (fun _ => True) logUnit U (m + d) A κ y = 0
  | 0, _, κ, y, hy => hA κ y hy
  | d + 1, hn, κ, y, hy => by
      classical
      have h42 : 4 * h + 2 ≤ nn h m₀ k (m + d) := (by omega : 4 * h + 2 ≤ 4 * h + 4).trans (hn (m + d) (by omega))
      have hr : restrictF (Qcomp h m₀ k (fun _ => True) logUnit U (m + d) A) (InBoxB (up h m₀ k (m + d) y) h κ) = 0 := by
        funext ν z
        simp only [restrictF]
        split_ifs with hz
        · exact Qcomp_eq_zero_of_cone U A hA d (fun l hl => hn l (by omega)) ν z (hy ν z hz)
        · rfl
      have e : Qcomp h m₀ k (fun _ => True) logUnit U (m + d + 1) A κ y =
          Qlin (Mpow h m₀ k (fun _ => True) logUnit U (m + d)) (up h m₀ k (m + d) y) κ h
            (restrictF (Qcomp h m₀ k (fun _ => True) logUnit U (m + d) A) (InBoxB (up h m₀ k (m + d) y) h κ)) := Qlin_restrict h42 _ _ _ κ
      exact e.trans ((congrArg _ hr).trans (map_zero _))

variable {S : SeqDom} {G : GaugeGroup N}

/-- A point of the lattice within `2a_{j+1}` of `Ω_{j+1}` lies in `Ω_j`, by the separation of the sequence. -/
theorem ef_mem_of_dinf_le (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {j : ℕ} (hj : 1 ≤ j) (hjk : j < S.k) {x z : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Ω (j + 1))
    (hz : Blocks.dinf z x ≤ 2 * S.L ^ (j + 1)) : S.ef z ∈ S.Ω j := by
  by_contra hn
  have h1 := S.toDomSeq.sep j hj hjk z (fun h => hn h) x hx
  change ((S.R * S.L ^ S.mM : ℕ) : ℝ) * (S.L : ℝ) ^ j < (Blocks.dinf z x : ℝ) at h1
  have h2 : S.R * S.L ^ S.mM * S.L ^ j < Blocks.dinf z x := by exact_mod_cast h1
  have h3 := Nat.mul_le_mul_right (S.L ^ j) hRM
  have h4 : 2 * S.L ^ (j + 1) = 2 * S.L * S.L ^ j := by ring
  omega

/-- **The averages at the bonds of the layers vanish if they vanish at the bonds of the layers of the sequence cut off at `m`.** -/
theorem Qseq_eq_zero_of_truncate (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {W : Set (Site (SequenceAverages.N0 S))} (hW : SupportCollar S W) {m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ S.k)
    (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S))
    (hA : ∀ c ∈ retainedLayerBonds (S.truncate m) (S.ef '' W), Qseq (S.truncate m) (fun _ => True) logUnit U A c = 0) :
    ∀ c ∈ retainedLayerBonds S (S.ef '' W), Qseq S (fun _ => True) logUnit U A c = 0 := by
  intro c hc
  have hWm : SupportCollar (S.truncate m) W := fun x y hy hd => hW x y (by rwa [S.truncate_Ω_of_le hm] at hy) hd
  rcases lt_trichotomy c.1.1 m with hlt | heq | hgt
  · exact hA ⟨c.1, (dataExtension_bond_below_truncation S m c.1 hlt).2 c.2⟩ hc
  · obtain ⟨⟨j, y, μ⟩, hb⟩ := c
    obtain rfl : j = m := heq
    exact hA ⟨(j, y, μ), (dataExtension_bond_at_truncation S j hmk y μ).2 ⟨hb.2.1, hb.2.2.1⟩⟩ hc
  -- a layer above `m`
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
  have hq : (c.1.1, initialFine S c, c.1.2.2) ∈ QB S := rowIndex_mem S c
  have hck : c.1.1 ≤ S.k := c.2.1
  have hmem : ∀ z ∈ Xc S c.1.1 (initialFine S c) c.1.2.2, S.ef z ∈ S.Ω m := fun z hz => by
    obtain ⟨h1, h2⟩ := dinf_Xc S hz
    have key : ∀ x, S.ef x ∈ S.Ω c.1.1 → Blocks.dinf z x ≤ 2 * S.L ^ c.1.1 → S.ef z ∈ S.Ω m := fun x hx hzx => by
      rw [hd] at hx hzx
      exact S.Ω_anti (show m ≤ m + d by omega) (ef_mem_of_dinf_le hRM (by omega) (by omega) hx hzx)
    have hq' := hq
    simp only [QB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and] at hq'
    rcases hq'.2.2.2.1 with h | h
    · exact key _ h h1
    · exact key _ (by rw [ef_ynext]; exact h) h2
  have hcone := coneB_Xc_active S (fun l hl => RetainedInteriorAveragesStep.level_size S hl) (P := fun _ z => S.ef z ∈ S.Ω m) hq fun ν z hz _ => hmem z hz
  have hh : 1 ≤ hS S := by have := S.three_le_L; have := L_eq S; omega
  have hz : ∀ κ y, ConeB (hS S) S.mT S.k (fun _ z => S.ef z ∈ S.Ω m) m κ y → Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U m A κ y = 0 := fun κ y hy => by
    have h1 := coneB_ups hh m hmk (fun l hl => RetainedInteriorAveragesStep.level_size S (by omega)) κ y hy
    have hlat := RetainedUnit.inLat_ups S hmk y
    have hcy : crd S m (S.ef (SFCov.ups (hS S) S.mT S.k m y)) = y :=
      RetainedUnit.ups_injective' _ _ _ m hmk (ups_crd_ef S hmk hlat)
    have hb : IsLayerBond (S.truncate m) (m, S.ef (SFCov.ups (hS S) S.mT S.k m y), κ) :=
      (dataExtension_bond_at_truncation S m hmk _ κ).2 ⟨S.ef_mem_TL_of hlat, Or.inl h1⟩
    have h2 := hA ⟨_, hb⟩ (GridMaps.rlb_of_pos (S.truncate m) hWm hRM ⟨_, hb⟩ hm)
    have h3 : Qseq (S.truncate m) (fun _ => True) logUnit U A ⟨_, hb⟩ =
        Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U m A κ (crd S m (S.ef (SFCov.ups (hS S) S.mT S.k m y))) := rfl
    rw [h3, hcy] at h2
    exact h2
  have hd' : c.1.1 = m + (d + 1) := by omega
  rw [Qseq_apply]
  have hfin := Qcomp_eq_zero_of_cone U A hz (d + 1) (fun l hl => RetainedInteriorAveragesStep.level_size S (by omega))
  rw [← hd'] at hfin
  have h5 := hfin c.1.2.2 _ hcone
  rwa [ef_initialFine] at h5

/-- **A critical field is critical for the sequence cut off at a scale `m ≥ 1`.** -/
theorem supportedCriticalField_truncate {hG : G.LieInput} (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {W : Set (Site (SequenceAverages.N0 S))} (hW : SupportCollar S W) {m : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ S.k) {U : SupportedConfig S W N} (h : SupportedCriticalField S hG W U) : SupportedCriticalField (S.truncate m) hG W U :=
  fun A hA hAW hQ => h A hA hAW (Qseq_eq_zero_of_truncate hRM hW hm hmk _ A hQ)

end CoreLean.WilsonLoop

end
