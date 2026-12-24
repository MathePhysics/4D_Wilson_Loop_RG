module

public import CoreLean.RetainedMinimalOrbit
public import CoreLean.RetainedMinimalOrbitData

@[expose] public section

/-! The regularity and layer averages of the preceding truncation in the
minimal-orbit induction. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RelativeAverage MultiscaleAverages
  LatticePaths RetainedGauge RetainedInteriorStraddling
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- A move to the next truncation preserves the old bounds on the
preceding domains, with at most a factor of `L³` on the added domain. -/
theorem minimalOrbit_regularField_next {G : GaugeGroup N} (hG : G.LieInput)
    (S : SeqDom) (j : ℕ) (hj : j < S.k) (U : Cfg[S])
    {α : ℝ} (hα : 0 ≤ α) (hReg : RegularField (S.truncate j) hG U α) :
    RegularField (S.truncate (j + 1)) hG U ((S.L : ℝ)^3 * α) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLp : (0 : ℝ) < S.L := zero_lt_one.trans_le hL
  have hα' : α ≤ (S.L : ℝ)^3 * α :=
    le_mul_of_one_le_left hα (one_le_pow₀ hL)
  have hL₂ : (S.L : ℝ)^2 ≤ (S.L : ℝ)^3 := by
    rw [pow_succ _ 2]
    exact le_mul_of_one_le_right (sq_nonneg _) hL
  refine ⟨hReg.1, fun l hl => ?_⟩
  by_cases hLow : l ≤ j
  · have hOld : (S.truncate (j + 1)).Ω l = (S.truncate j).Ω l :=
      (S.truncate_Ω_of_le (hLow.trans (Nat.le_succ j))).trans
        (S.truncate_Ω_of_le hLow).symm
    refine ⟨?_, ?_⟩
    · intro i k x hik hx
      rw [hOld] at hx
      exact ((hReg.2 l hl).1 i k x hik hx).trans (mul_le_mul_of_nonneg_right hα' (sq_nonneg _))
    · intro i x hx hx'
      rw [hOld] at hx hx'
      exact ((hReg.2 l hl).2 i x hx hx').trans
        (div_le_div_of_nonneg_right hα' (pow_nonneg (Lattices.sp_pos S.Lpos l).le 3))
  by_cases hLast : l = j + 1
  · subst l
    have hSub : (S.truncate (j + 1)).Ω (j + 1) ⊆ (S.truncate j).Ω j := by
      rw [S.truncate_Ω_of_le (le_refl (j + 1)), S.truncate_Ω_of_le (le_refl j)]
      exact S.Ω_succ j
    have ha : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
    have hP :
        (a0 S / sp S.L S.k j)^2 = (S.L : ℝ)^2 * (a0 S / sp S.L S.k (j + 1))^2 := by
      rw [SeqDom.sp_succ]
      field_simp [hLp.ne', ha.ne']
    have hJ : α / sp S.L S.k j ^ 3 =
        (S.L : ℝ)^3 * α / sp S.L S.k (j + 1) ^ 3 := by
      rw [SeqDom.sp_succ]
      field_simp [hLp.ne', ha.ne']
    refine ⟨?_, ?_⟩
    · intro i k x hik hx
      have hx₀ : PlaqIn (S.ef ⁻¹' (S.truncate j).Ω j) i k x :=
        ⟨hSub hx.1, hSub hx.2.1, hSub hx.2.2.1, hSub hx.2.2.2⟩
      have h := (hReg.2 j hj.le).1 i k x hik hx₀
      change hs ((plaq U i k x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j)^2 at h
      rw [hP, ← mul_assoc, mul_comm α] at h
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL₂ hα) (sq_nonneg _))
    · intro i x hx hx'
      have h := (hReg.2 j hj.le).2 i x (hSub hx) (hSub hx')
      change ‖current (PairConcrete.aC S) hG U i x‖ ≤ α / (sp S.L S.k j)^3 at h
      rwa [hJ] at h
  have hEmpty : (S.truncate (j + 1)).Ω l = ∅ := S.truncate_Ω_of_lt (by omega)
  refine ⟨fun i k x _ hx => ?_, fun i x hx _ => ?_⟩
  · exact (Set.notMem_empty _ (hEmpty ▸ hx.1)).elim
  · exact (Set.notMem_empty _ (hEmpty ▸ hx)).elim

/-- Evaluating the new last-layer average of a lower solution requires
only its prescribed lower-layer data. -/
theorem minimalOrbit_last_layer_average (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Cfg[S]) (W : LBond (S.truncate j) → GLN)
    (hData : layerData (S.truncate j) U = W)
    (c : LBond (S.truncate (j + 1))) (hc : c.scale = j + 1) :
    layerData (S.truncate (j + 1)) U c = dataExtensionAverage S j W c := by
  classical
  let yPhys : Tor (ellT S.L S.mT) := c.val.2.1
  let y := crd S (j + 1) yPhys
  let i := c.val.2.2
  have hyOld : yPhys ∈ S.TL c.scale := c.property.2.1
  have hy : yPhys ∈ S.TL (j + 1) := by simpa only [hc] using hyOld
  have hY : levelPoint S (j + 1) y = yPhys := levelPoint_crd S hj.succ_le hy
  have hY' : levelPoint S (j + 1) (y + unit _ i) = yPhys + step S (j + 1) i := by
    rw [levelPoint_step S (j := j + 1) hj.succ_le, hY]
  have hEnds := c.property.2.2.1
  change yPhys ∈ (S.truncate (j + 1)).Ω c.scale ∨
    yPhys + step S c.scale i ∈ (S.truncate (j + 1)).Ω c.scale at hEnds
  rw [hc, S.truncate_Ω_of_le (le_refl (j + 1))] at hEnds
  have hIn : levelPoint S (j + 1) y ∈ S.Ω (j + 1) ∨
      levelPoint S (j + 1) (y + unit _ i) ∈ S.Ω (j + 1) := by rwa [hY, hY']
  let log := fun g : GLN => LogM (g : Mat)
  let W' : Config N (nn (hS S) S.mT S.k j) := layerConfig (S.truncate j) W j
  unfold layerData
  change averaged S U c.scale i (crd S c.scale c.val.2.1) = _
  rw [hc]
  change Mcfg (hS S) S.mT S.k (fun _ => True) log j (averaged S U j) i y =
    Mcfg (hS S) S.mT S.k (fun _ => True) log j W' i y
  rw [Mcfg_LogM, Mcfg_LogM]
  have hSize := RetainedInteriorAveragesStep.level_size S hj
  refine avgM_local (by omega : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j) ?_
  intro ν x hx _
  have hΩ := (dataExtension_active_pair_sites S hj hRM y i hIn hx).1
  have hRow : SequenceIndex.IsLayerBond (S.truncate j) (j, levelPoint S j x, ν) :=
    (dataExtension_bond_at_truncation S j hj.le _ _).mpr
      ⟨levelPoint_mem_lattice S hj.le x, Or.inl hΩ⟩
  change averaged S U j ν x =
    (if hq : SequenceIndex.IsLayerBond (S.truncate j) (j, levelPoint S j x, ν) then
      W ⟨_, hq⟩ else 1)
  rw [dite_eq_left hRow, ← hData]
  change averaged S U j ν x = averaged S U j ν (crd S j (levelPoint S j x))
  rw [levelCoordinates S hj.le]

/-- All lower rows agree exactly. On the new last layer the data are
within the bound furnished by the descending extension. -/
theorem minimalOrbit_nearby_data (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    {G : GaugeGroup N} (U : Cfg[S]) (V : LBond (S.truncate (j + 1)) → GLN)
    (W : LBond (S.truncate j) → GLN) {C₁ ε : ℝ} (hErr : 0 ≤ C₁ * ε)
    (hData : layerData (S.truncate j) U = W) (hDescent : MinimalOrbitDataDescent G S j V W C₁ ε) :
    ∃ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) ∧
      (∀ c : LBond (S.truncate (j + 1)), c.scale ≤ j →
        layerData (S.truncate (j + 1)) U c = gaugeLayerData (S.truncate (j + 1)) V u c) ∧
      ∀ c : LBond (S.truncate (j + 1)),
        ‖((layerData (S.truncate (j + 1)) U c *
          (gaugeLayerData (S.truncate (j + 1)) V u c)⁻¹ : GLN) : Mat) - 1‖ ≤ C₁ * ε := by
  obtain ⟨u, hu, hKeep, hLast⟩ := hDescent
  have hOld (c : LBond (S.truncate (j + 1))) (hc : c.scale ≤ j) :
      layerData (S.truncate (j + 1)) U c = gaugeLayerData (S.truncate (j + 1)) V u c := by
    obtain ⟨d, hd, hWd⟩ := hKeep c hc
    rw [← hWd, ← hData]
    change averaged S U c.val.1 c.val.2.2 (crd S c.val.1 c.val.2.1) =
      averaged S U d.val.1 d.val.2.2 (crd S d.val.1 d.val.2.1)
    rw [hd]
  refine ⟨u, hu, hOld, fun c => ?_⟩
  by_cases hc : c.scale ≤ j
  · simpa only [hOld c hc, mul_inv_cancel, Units.val_one, sub_self, norm_zero] using hErr
  have hc' : c.scale = j + 1 := by
    have h := c.property.2.2.1
    have hLe : c.scale ≤ j + 1 := by
      by_contra! hgt
      let y : Tor (ellT S.L S.mT) := c.val.2.1
      change y ∈ (S.truncate (j + 1)).Ω c.scale ∨
        y + step S c.scale c.val.2.2 ∈ (S.truncate (j + 1)).Ω c.scale at h
      rw [S.truncate_Ω_of_lt hgt] at h
      exact h.elim (Set.notMem_empty _) (Set.notMem_empty _)
    omega
  rw [minimalOrbit_last_layer_average S hj hRM U W hData c hc']
  exact hLast c hc'

end

end CoreLean.RetainedVariational
