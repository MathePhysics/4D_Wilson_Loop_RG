module

public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.LocalisedComparison
public import CoreLean.WilsonLoop.Core.TermGaugeInvariance

/-!
# The boundary fields are defined at a regular background

Core, `def:boundary-field`, "defined": the localised minimiser `U_𝖸(𝐔)` of every step of a formation is a minimal configuration of regular data, if the
configuration `𝐔` is regular on the sets `𝖸` of the steps.

## Main statements

* `MinimiserConstants.exists_isRegularData_mixed`: the mixed data of the averages of a regular field in the axial gauge are regular for the localised sequence.
* `MinimiserConstants.exists_isBoundaryDefined`: the boundary fields of a formation are defined at a field which is regular on the sets `𝖸` of its steps.
* `MinimiserConstants.exists_isBoundaryDefined_background`: the boundary fields of a term of a density are defined at its background.

## References

* Core, `def:boundary-field`, `lem:boundary-covariance`(i), `lem:localised-background`, `thm:minimiser`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices Blocks DomainSeq

/-- A field which is regular for a sequence of domains is regular on the same set for a sequence with smaller domains. -/
theorem mem_regularFields_of_Ω_subset {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
    {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} (h : ∀ j, D'.Ω j ⊆ D.Ω j) {W : Finset (Site S.size)} {hG : G.LieInput} {α : ℝ}
    {U : SupportField G W} (hU : U ∈ regularFields D W hG α) : U ∈ regularFields D' W hG α :=
  ⟨fun j hj p hp => hU.1 j hj p (plaquettesIn_mono (Finset.inter_subset_inter_left (h j)) hp),
    fun j hj b hb hb' => hU.2 j hj b hb (bondsIn_mono (h j) hb')⟩

/-! ### The extension of a regular field by its data -/

/-- **A field which is regular on its support is regular beyond it where its data are** (Core, `def:regular-fields`, the remark after `def:label`): let `U`
be a regular field on `W` with the data `V`, where `W` contains the sites which touch `Ω_1`, and let the plaquettes of the datum of the layer `0` in
`Y \ Ω_1` be at most `β`. Then the extension of `U` by the datum is regular on `Y`. A plaquette which does not lie in `W` has no corner in `Ω_1`, so its
bonds are bonds of the layer `0`, where the extension equals the datum; the current at a bond is bounded by the plaquettes at it. -/
theorem restrict_extend_mem_regularFields [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W Y : Finset (Site S.size)} (hG : G.LieInput) {V : Data G S} {U : SupportField G W} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hU : U ∈ regularFields D W hG α) (hUV : U ∈ fieldsWithData hr D W V)
    (hW : ∀ x ∈ D.Ω 1, ∀ z, Cubes.Touch x z → z ∈ W) (hV : ∀ p ∈ plaquettesIn (Y \ D.Ω 1), (plaqDev V.background p : ℝ) ≤ β)
    (hs : Real.sqrt N * (α + β) ≤ 1 / 48) :
    SupportField.restrict Y (U.extend V.background) ∈ regularFields D Y hG (14 * N * (α + β)) := by
  set F := U.extend V.background with hF
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hαβ : 0 ≤ α + β := add_nonneg hα hβ
  have hM : α + β ≤ 14 * N * (α + β) := le_mul_of_one_le_left hαβ (by linarith only [hN])
  -- off `Ω_1` the extension is the datum
  have hoff : ∀ μ x, x ∉ D.Ω 1 → x + unit _ μ ∉ D.Ω 1 → F μ x = V.background μ x := by
    intro μ x h1 h2
    by_cases h : (μ, x) ∈ bondsIn W
    · obtain ⟨h3, h4⟩ := mem_bondsIn.1 h
      have e1 : ∀ T : Finset (Site S.size), (S.cells 0 (Nat.zero_le _)).centre (x.cast S.cellNum_zero.symm) ∈ T ↔ x ∈ T := fun T => by
        rw [S.centre_cells_zero_cast]
      have e2 : ∀ T : Finset (Site S.size), (S.cells 0 (Nat.zero_le _)).centre (x.cast S.cellNum_zero.symm + unit (S.cellNum 0) μ) ∈ T ↔
          x + unit _ μ ∈ T := fun T => by rw [S.centre_cells_zero_cast_add_unit]
      have h5 := hUV 0 (Nat.zero_le _) (μ, x.cast S.cellNum_zero.symm)
        (D.mem_layerBonds_zero.2 ⟨fun h => h1 ((e1 _).1 h), fun h => h2 ((e2 _).1 h)⟩) ((e1 W).2 h3) ((e2 W).2 h4)
      rw [S.fieldAverage_zero_apply hr _ S.cellNum_zero] at h5
      refine Eq.trans ?_ (h5.trans (GField.cast_apply_eq S.cellNum_zero (V 0) μ x).symm)
      rw [Site.cast_cast_symm]
    · exact SupportField.extend_of_notMem _ _ h
  -- a plaquette which does not lie in `W` has no corner in `Ω_1`
  have hcor : ∀ {x : Site S.size} {ν ρ : Fin 4}, ν ≠ ρ → ¬ plaqCorners x ν ρ ⊆ W → ∀ y ∈ plaqCorners x ν ρ, y ∉ D.Ω 1 := by
    intro x ν ρ hne h y hy hyΩ
    obtain ⟨z, hz, hzW⟩ := Finset.not_subset.1 h
    exact hzW (hW y hyΩ z (touch_of_corners hne (by simpa [plaqCorners] using hy) (by simpa [plaqCorners] using hz)))
  have hP : ∀ j ≤ S.k, ∀ x ν ρ, ν ≠ ρ → plaqCorners x ν ρ ⊆ Y ∩ D.Ω j → (plaqDev F (x, ν, ρ) : ℝ) ≤ (α + β) * (S.spacing 0 / S.spacing j) ^ 2 := by
    intro j hj x ν ρ hne hx
    by_cases h : plaqCorners x ν ρ ⊆ W
    · exact (plaqDev_extend_le_of_mem_regularFields D hG hα hU _ hj (Finset.subset_inter h (hx.trans Finset.inter_subset_right))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hβ) (sq_nonneg _))
    · have h1 := hcor hne h
      have hxc := mem_plaqCorners_self x ν ρ
      obtain rfl : j = 0 := by
        by_contra hj0
        exact h1 x hxc (D.Ω_anti (Nat.one_le_iff_ne_zero.2 hj0) (Finset.mem_inter.1 (hx hxc)).2)
      have h2 : plaqDev F (x, ν, ρ) = plaqDev V.background (x, ν, ρ) := plaqDev_congr fun b hb => by
        obtain ⟨h3, h4⟩ := mem_bondsIn.1 hb
        exact congrArg Subtype.val (hoff b.1 b.2 (h1 _ h3) (h1 _ h4))
      rw [h2, div_self (S.spacing_pos 0).ne', one_pow, mul_one]
      exact (plaqDev_le_of_forall_mem_plaquettesIn hβ hV fun y hy =>
        Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 (hx hy)).1, h1 y hy⟩).trans (le_add_of_nonneg_left hα)
  have hext : ∀ B, EqOnBondsIn Y ((SupportField.restrict Y F).extend B) F := fun B b hb => SupportField.extend_of_mem _ _ hb
  refine ⟨fun j hj p hp => ?_, fun j hj b hb hbj => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_plaquettesIn.1 hp
    rw [SupportField.plaqDev_extend_congr 1 F _ (plaquettesIn_mono Finset.inter_subset_left hp), SupportField.extend_restrict]
    exact (hP j hj p.1 p.2.1 p.2.2 h1.ne h2).trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))
  · rw [SupportField.current_extend_congr _ hG 1 F _ hb, SupportField.extend_restrict]
    have hsp : ∀ i, 0 < S.spacing i ^ 3 := fun i => pow_pos (S.spacing_pos i) 3
    by_cases h : b ∈ innerBondsIn W
    · rw [hF, SupportField.current_extend_congr _ hG V.background 1 U h]
      exact (hU.2 j hj b h hbj).trans (div_le_div_of_nonneg_right ((le_add_of_nonneg_right hβ).trans hM) (hsp j).le)
    · -- the bond has no end in `Ω_1`
      have h1 : b.2 ∉ D.Ω 1 := by
        rw [mem_innerBondsIn] at h
        push Not at h
        obtain ⟨ν, hν, h⟩ := h
        by_cases h2 : plaqCorners b.2 ν b.1 ⊆ W
        · exact hcor hν (h h2) b.2 (by simp [plaqCorners])
        · exact hcor hν h2 b.2 (mem_plaqCorners_self _ _ _)
      obtain rfl : j = 0 := by
        by_contra hj0
        exact h1 (D.Ω_anti (Nat.one_le_iff_ne_zero.2 hj0) (mem_bondsIn.1 hbj).1)
      have h3 := norm_current_le (S.spacing 0 : ℂ) hG F.toConfig b.1 b.2 hs (fun ν hν y hy => by
          refine (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
          obtain ⟨h4, h5⟩ := mem_innerBondsIn.1 hb ν hν
          have h6 : plaqCorners y ν b.1 ⊆ Y := by
            rcases Finset.mem_insert.1 hy with rfl | hy
            · exact h4
            · rw [Finset.mem_singleton.1 hy]; exact h5
          have h7 := hP 0 (Nat.zero_le _) y ν b.1 hν (by rwa [D.Ω_zero, Finset.inter_univ])
          rwa [div_self (S.spacing_pos 0).ne', one_pow, mul_one] at h7)
        fun ν _ Z => by
          rw [G.opNorm_Ad (GField.val_mem F _)]
          linarith only [norm_nonneg Z]
      refine h3.trans ?_
      have h4 : ‖(S.spacing 0 : ℂ)‖⁻¹ ^ 3 = (S.spacing 0 ^ 3)⁻¹ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le, inv_pow]
      have h5 : 27 / 2 * Real.sqrt N * ‖(S.spacing 0 : ℂ)‖⁻¹ ^ 3 * (Real.sqrt N * (α + β)) = 27 / 2 * N * (α + β) * (S.spacing 0 ^ 3)⁻¹ := by
        rw [h4]
        have h6 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
        linear_combination 27 / 2 * (α + β) * (S.spacing 0 ^ 3)⁻¹ * h6
      rw [h5, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hαβ) (inv_nonneg.2 (hsp 0).le)
      linarith only [hN]

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The mixed data of a regular field are regular for the localised sequence** (Core, `def:boundary-field`(i), (iii), with `thm:minimiser`): for the
numbers `K` of `thm:minimiser` and a block size `M_c = L^{eMc}` large for `K`, let `Y ⊆ Ω_n` be a union of cubes of the side `M_c a_{n+1}` such that two
sites outside `Ω_{n+1} ∩ Ω_{n+1}(Y)` within `L^{n+1}` lie on the same side of `Ω_{n+1}`, and let `F` be regular on `Y` with a small constant and in the
axial gauge there. Then `Y` contains the blocks of the layers and the bonds with an end in `Ω_1` of the sequence localised to `Y`, `thm:minimiser` holds on
`Y`, and the mixed data of the averages of `F` of the orders `n + 1` and `n` are regular with the constant `a^v_1`. -/
theorem exists_isRegularData_mixed (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c : ℝ, 0 < c ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k), D.Ω (n + 2) = ∅ →
    ∀ {Y : Finset (Site S.size)}, (∀ hg : eMc + (n + 1) ≤ S.mT + S.k, (S.grid (eMc + (n + 1)) hg).IsUnion Y) → Y ⊆ D.Ω n →
      (∀ x x', x ∉ (D.boundarySeq P Y n hn).Ω (n + 1) → x' ∉ (D.boundarySeq P Y n hn).Ω (n + 1) → dinf x x' ≤ S.L ^ (n + 1) →
        (x ∈ D.Ω (n + 1) ↔ x' ∈ D.Ω (n + 1))) →
    2 * S.L ≤ 27 * S.L ^ P.eMc ∧ (D.boundarySeq P Y n hn).ContainsLayerBlocks Y ∧ (D.boundarySeq P Y n hn).ContainsΩOneBonds Y ∧
      MinimalOrbit P.hr (D.boundarySeq P Y n hn) Y P.hG P.a₀v P.a₁v K.B₃ ∧
      ∀ {F : GField G S.size} {α : ℝ}, 0 ≤ α → α ≤ c → SupportField.restrict Y F ∈ regularFields D Y P.hG α →
        (∀ x ∈ Y, ∀ l < D.toDomSeq.sc x, (TransportRule.mean S P.hr P.hG).chainStep P.hr F l x = 1) →
        IsRegularData P.hr (D.boundarySeq P Y n hn) Y
          (D.boundaryData P n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)) P.a₁v := by
  intro K hK
  by_cases hL : 3 ≤ L ∧ Odd L
  swap
  · exact ⟨0, fun _ _ => ⟨1, one_pos, fun {S} hS => absurd ⟨hS ▸ S.three_le_L, hS ▸ S.odd_L⟩ hL⟩⟩
  obtain ⟨cs, hcs, Hmix⟩ := exists_norm_fieldAverage_sub_mixedData_le_on (N := N) hG hr L
  obtain ⟨r₂, C₂, hr₂, hC₂, Hreg⟩ := exists_isRegularData_of_fieldAverage_close hG hr L
  refine ⟨K.eM₁ + K.R₂ + 30, fun eMc heMc₀ => ?_⟩
  set A : ℝ := max 1 (4 * (59 * Real.sqrt N)) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  set T : ℝ := 2 * (L : ℝ) ^ 2 + 2 * A with hT
  have hT1 : 1 ≤ T := by linarith only [hT, hL2, hA1]
  have hCT : 1 ≤ C₂ * T := one_le_mul_of_one_le_of_one_le hC₂ hT1
  have hTC : T ≤ C₂ * T := le_mul_of_one_le_left (zero_le_one.trans hT1) hC₂
  have ha₁ := K.a₁v_pos
  set κ : ℝ := min cs (min r₂ K.a₁v) with hκ
  have hκ0 : 0 < κ := lt_min hcs (lt_min hr₂ ha₁)
  refine ⟨κ / (C₂ * T), div_pos hκ0 (one_pos.trans_le hCT), ?_⟩
  intro S hSL e he R _ D P hPr hPe hPM hPa₀ hPa₁ n hn hΩ Y hYu hYΩ hside
  obtain ⟨r', hr', hG', 𝔱, e', he', hle, hR, M', a, b⟩ := P
  dsimp only at hPr hPe hPM hPa₀ hPa₁
  obtain rfl := hPr.symm
  obtain rfl := hPe.symm
  obtain rfl := hPM.symm
  obtain rfl := hPa₀.symm
  obtain rfl := hPa₁.symm
  subst hSL
  -- the sizes of the blocks
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have h3L := S.three_le_L
  have hLp : 0 < S.L := S.L_pos
  have hKR := K.twentyOne_mul_le_R₂
  have hKe2 := K.two_le_eM₁
  have heM₁ : K.eM₁ ≤ S.mT + S.k := by omega
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h => Nat.pow_le_pow_right hLp h
  have hMc : K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc := by
    calc K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ K.R₂ * S.L ^ K.eM₁ := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ = S.L ^ (K.R₂ + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hTen : 10 * S.L ^ K.eM₁ < S.L ^ S.mT := by
    have h27 : 3 ^ 3 ≤ S.L ^ 3 := Nat.pow_le_pow_left h3L 3
    calc 10 * S.L ^ K.eM₁ < S.L ^ 3 * S.L ^ K.eM₁ := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hLp _)
      _ = S.L ^ (3 + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hLe : S.L ≤ S.L ^ eMc := Nat.le_self_pow (by omega) _
  have hRM' : 2 * S.L ≤ 27 * S.L ^ eMc := by omega
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ := (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
  -- the localised sequence with its support
  set D' : DomainSeq S eMc he' 27 := D.boundarySeq ⟨r, hr', hG', 𝔱, eMc, he', hle, hR, K.M₁, K.a₀v, K.a₁v⟩ Y n hn with hD'
  have hM₁ : 0 < K.M₁ := pow_pos hLp _
  have hgr : eMc + 1 ≤ S.mT + S.k := by omega
  have hYn := hYu (by omega)
  have hYu' : (S.grid (eMc + 1) hgr).IsUnion Y := hYn.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  let WK : D'.Support K.eM₁ heM₁ K.R₂ := localisedSeqSupport (D := D) (heMc_le := hle) (hR := hR)
    (hYu'.of_dvd (Scales.grid_side_dvd _ _ (by omega))) (fun _ => hYu') hM₁ hMc
  have hsub : ∀ i, D'.Ω i ⊆ D.Ω i := fun i => boundarySeq_Ω_subset i
  have hD'2 : ∀ i, n + 2 ≤ i → D'.Ω i = ∅ := fun i hi => Finset.subset_empty.1 ((hsub i).trans ((D.Ω_anti hi).trans_eq hΩ))
  refine ⟨hRM', WK.containsLayerBlocks hRM' hR2, WK.containsΩOneBonds (by omega : 0 < K.R₂),
    hK D' ⟨rfl, by omega, hMc.trans (Nat.le_mul_of_pos_left _ (by omega)), hTen⟩ heM₁ WK, ?_⟩
  intro F α hα hαc hFr hFax
  -- the numbers
  have hακ : C₂ * T * α ≤ κ := by rw [mul_comm]; exact (le_div_iff₀ (one_pos.trans_le hCT)).1 hαc
  have hTα : T * α ≤ κ := (mul_le_mul_of_nonneg_right hTC hα).trans hακ
  have hα1 : α ≤ T * α := le_mul_of_one_le_left hα hT1
  have hTe : T * α = 2 * ((S.L : ℝ) ^ 2 * α) + 2 * (A * α) := by rw [hT]; ring
  have hLα : 0 ≤ (S.L : ℝ) ^ 2 * α := by positivity
  have hAα : 0 ≤ A * α := mul_nonneg (zero_le_one.trans hA1) hα
  have hUe : (SupportField.restrict Y F).extend F = F := SupportField.extend_restrict F
  -- the averages of `F` near the mixed data
  set V' : Data G S := mixedData S hr' (D.Ω (n + 1)) n hn (fieldAverage S hr' (n + 1) hn F) (fieldAverage S hr' n hnk F) with hV'
  have hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ Y → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ Y →
      ‖((fieldAverage S hr' i hi ((SupportField.restrict Y F).extend F) b.1 b.2 : GLN) : Mat) - (V' i b.1 b.2 : GLN)‖ ≤ A * α := by
    intro i hi b hb h1 h2
    rw [hUe]
    obtain ⟨h0, h3, h4⟩ := D'.mem_layerBonds.1 hb
    have hcase : i ≤ n ∨ i = n + 1 := by
      by_contra h
      rw [hD'2 i (by omega)] at h0
      exact h0.elim (Finset.notMem_empty _) (Finset.notMem_empty _)
    rcases hcase with h | rfl
    · have h5 : D'.Ω (n + 1) ⊆ D'.Ω (i + 1) := D'.Ω_anti (Nat.succ_le_succ h)
      have h6 : (S.cells i hi).centre b.2 ∈ D.Ω (n + 1) ↔ (S.cells i hi).centre (b.2 + unit _ b.1) ∈ D.Ω (n + 1) :=
        hside _ _ (fun h' => h3 (h5 h')) (fun h' => h4 (h5 h'))
          ((CubeGrid.dinf_centre_add_unit_le (S.cells _ hi) b.2 b.1).trans (hple (h.trans n.le_succ)))
      exact Hmix rfl D (by omega) n hn (fun _ => hYn.of_dvd (Scales.grid_side_dvd _ _ (by omega))) hFax hα
        ((hα1.trans hTα).trans (min_le_left _ _))
        (fun j _ _ hj x ν ρ hx => by
          have h7 := plaqDev_extend_le_of_mem_regularFields D hG' hα hFr F (hj.trans hn) (hx.trans (Finset.inter_comm _ _).le)
          rwa [hUe] at h7) h b.1 b.2 (Finset.mem_inter.2 ⟨hYΩ h1, h1⟩) (Finset.mem_inter.2 ⟨hYΩ h2, h2⟩) h6
          (by rw [hΩ]; exact Finset.notMem_empty _) (by rw [hΩ]; exact Finset.notMem_empty _)
    · rw [hV', mixedData_of_mem hn (Scales.mem_bondsMeeting.2 (h0.imp (fun h => hsub _ h) fun h => hsub _ h)), fieldAverage_straightExt_self, sub_self, norm_zero]
      exact hAα
  have h := Hreg rfl (D := D) (D' := D') hRM' hsub WK (by omega) (by omega) subset_rfl hα hFr.1 F V' hAα hdev (by linarith only [hTe, hAα])
    (by linarith only [hTe, hLα]) (hTα.trans ((min_le_right _ _).trans (min_le_left _ _)))
  exact h.mono (by rw [← mul_assoc]; exact hακ.trans ((min_le_right _ _).trans (min_le_right _ _)))

end MinimiserConstants

/-! ### The formation of a label -/

namespace Label

variable {G : GaugeGroup N} {C : CubeSystem}

/-- The domains of a label lie in those of the label which a step forms from it. -/
theorem Ω_subset_step_Ω {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (j : ℕ) :
    ℓ.Ω j ⊆ (ℓ.step σ hLR).Ω j := by
  by_cases hj : j = n + 1
  · rw [ℓ.Ω_of_lt j (by omega)]; exact Finset.empty_subset _
  · rw [ℓ.step_Ω_of_ne _ _ hj]

/-- **The sets `𝖸` of the steps of a formation** (Core, `def:boundary-field`(i)): the set of the index `n + 1` is that of the step to the order `n + 1`;
an operation keeps the sets. -/
def Formation.stepSets : {n : ℕ} → {ℓ : Label C n} → ℓ.Formation → ℕ → Finset (Site C.size)
  | _, _, .zero => fun _ => ∅
  | _, _, @Formation.step _ n ℓ f _ σ hLR => Function.update (stepSets f) (n + 1) ((ℓ.step σ hLR).boundaryRegion n)
  | _, _, .operation f _ _ => stepSets f

/-- There is no step of the index `0`. -/
theorem Formation.stepSets_zero {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) : f.stepSets 0 = ∅ := by
  induction f with
  | zero => rfl
  | @step n ℓ f hk σ hLR ih => exact (Function.update_of_ne (Nat.succ_ne_zero n).symm ..).trans ih
  | @operation n ℓ f ρ hLR ih => exact ih

/-- The sets `𝖸` of the steps after the first lie in `Ω_1`. -/
theorem Formation.stepSets_subset_Ω_one {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {i : ℕ} (hi : 2 ≤ i) : f.stepSets i ⊆ ℓ.Ω 1 := by
  induction f with
  | zero => exact Finset.empty_subset _
  | @step n ℓ f hk σ hLR ih =>
    by_cases h : i = n + 1
    · subst h
      have he : (f.step hk σ hLR).stepSets (n + 1) = (ℓ.step σ hLR).boundaryRegion n := Function.update_self ..
      rw [he]
      exact ((ℓ.step σ hLR).boundaryRegion_subset n).trans (((ℓ.step σ hLR).Λ_subset_Ω n).trans
        ((ℓ.step σ hLR).toDomainSeq.Ω_anti (by omega : 1 ≤ n)))
    · have he : (f.step hk σ hLR).stepSets i = f.stepSets i := Function.update_of_ne h ..
      rw [he]
      exact ih.trans (ℓ.Ω_subset_step_Ω σ hLR 1)
  | @operation n ℓ f ρ hLR ih => exact ih.trans (ℓ.Ω_subset_rLabel_Ω ρ hLR 1)

/-- The set `W⁺` contains the sites which touch `Ω_1`. -/
theorem mem_supportPlus_of_touch {n : ℕ} (ℓ : Label C n) (hn : 1 ≤ n) {x z : Site C.size} (hx : x ∈ ℓ.Ω 1) (h : Cubes.Touch x z) :
    z ∈ ℓ.supportPlus := by
  have hc : (C.pi 1 (hn.trans ℓ.ord_le)).cubeOf x ∈ (C.pi 1 (hn.trans ℓ.ord_le)).inner (ℓ.Ω 1) := by
    rw [← (ℓ.isUnion_Ω 1 hn).unionSites_inner, CubeGrid.mem_unionSites] at hx
    exact hx
  rw [ℓ.supportPlus_of_one_le hn, CubeGrid.mem_unionSites, Cubes.mem_enlargeIter]
  exact ⟨_, hc, ((C.pi 1 (hn.trans ℓ.ord_le)).near_cubeOf_of_dinf_le h).mono (by norm_num)⟩

end Label

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

open Label

/-- **The boundary fields of a formation are defined at a regular field** (Core, `def:boundary-field`, `lem:boundary-covariance`(i), "defined"): for the
numbers `K` of `thm:minimiser` and a block size `M_c` large for `K` there is a `c > 0`, depending on `L`, `G`, `K` and `M_c` only, such that the boundary
fields of every formation of a label are defined at every field which on the sets `𝖸` of its steps is regular for the label with a constant `α ≤ c`. -/
theorem exists_isBoundaryDefined (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c : ℝ, 0 < c ∧
    ∀ {C : CubeSystem}, C.L = L → ∀ P : BoundaryParams C G, P.r = r → P.eMc = eMc → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    ∀ {F : GField G C.size} {α : ℝ}, 0 ≤ α → α ≤ c → ∀ {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation),
      (∀ i, i ≤ n → SupportField.restrict (f.stepSets i) F ∈ regularFields ℓ.toDomainSeq (f.stepSets i) P.hG α) → f.IsBoundaryDefined P F := by
  intro K hK
  obtain ⟨eMc₀, H⟩ := exists_isRegularData_mixed hr hG L K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c, hc, H⟩ := H eMc heMc
  refine ⟨c, hc, fun {C} hCL P hPr hPe hPM hPa₀ hPa₁ F α hα hαc n ℓ f => ?_⟩
  induction f with
  | zero => exact fun _ => trivial
  | @step n ℓ f hk σ hLR ih =>
    intro hF
    refine ⟨ih fun i hi => ?_, ?_⟩
    · have h := hF i (hi.trans n.le_succ)
      have he : (f.step hk σ hLR).stepSets i = f.stepSets i := Function.update_of_ne (by omega) ..
      rw [he] at h
      exact mem_regularFields_of_Ω_subset (ℓ.Ω_subset_step_Ω σ hLR) h
    · have hF' := hF (n + 1) le_rfl
      have he : (f.step hk σ hLR).stepSets (n + 1) = (ℓ.step σ hLR).boundaryRegion n := Function.update_self ..
      rw [he] at hF'
      have hPc := P.eMc_add_two_le
      obtain ⟨-, h1, h2, h3, h4⟩ := H (S := C.toScales) hCL (ℓ.step σ hLR).toDomainSeq P.toBoundaryNumbers hPr hPe hPM hPa₀ hPa₁ hk
        ((ℓ.step σ hLR).Ω_of_lt (n + 2) (by omega)) (Y := (ℓ.step σ hLR).boundaryRegion n)
        (fun hg => by
          have hdvd : ∀ j (hj : j ≤ n + 1), n ≤ j → (C.grid (eMc + (n + 1)) hg).side ∣ (C.pi j (hj.trans hk)).side := fun j hj hj' =>
            Scales.grid_side_dvd _ _ (by omega)
          rw [Label.boundaryRegion_step_eq_outerRegion_sdiff]
          refine ((ℓ.step σ hLR).isUnion_outerRegion n.le_succ (hdvd n n.le_succ le_rfl) fun h0 h1 =>
            Scales.grid_side_dvd _ _ (by omega)).sdiff
            (((ℓ.step σ hLR).isUnion_Λ (n + 1) le_rfl).of_dvd (hdvd (n + 1) le_rfl n.le_succ)))
        (((ℓ.step σ hLR).boundaryRegion_subset n).trans ((ℓ.step σ hLR).Λ_subset_Ω n))
        (fun x x' hx hx' hd => mem_step_Ω_iff_of_dinf_le P hx hx' hd)
      refine ⟨h1, h2, ⟨_, h3⟩, ?_⟩
      -- the axial gauge of the label
      obtain ⟨u, ⟨-, hu⟩, -⟩ := (ℓ.step σ hLR).toDomainSeq.existsUnique_isAxialGauge_gauge (𝔱 := TransportRule.mean C.toScales P.hr P.hG) (hr := P.hr) F
      have h5 := h4 (F := F.gauge ⇑u) hα hαc (gauge_mem_regularFields hF' _) fun x _ => hu x
      have h6 := isRegularData_boundaryData_gauge (P := P) (F := F.gauge ⇑u) h5 fun x => (u x)⁻¹
      have h7 : (F.gauge ⇑u).gauge (fun x => (u x)⁻¹) = F := by
        rw [GField.gauge_gauge]
        exact (congrArg F.gauge (funext fun x => inv_mul_cancel (u x))).trans (GField.gauge_one F)
      rwa [h7] at h6
  | @operation n ℓ f ρ hLR ih =>
    intro hF
    exact ih fun i hi => mem_regularFields_of_Ω_subset (fun j => ℓ.Ω_subset_rLabel_Ω ρ hLR j) (hF i hi)

end MinimiserConstants

/-! ### The background of a term -/

/-- **The bare field of a term is regular near the first region of small fields**: at the fields of the history set at which `χ_n(Ω_n)` does not vanish, the
plaquettes of the datum of the layer `0` which lie in the set `𝖸` of the first step and outside `Ω_1` are at most `ε`. This is `lem:old-tests`(i) for
`n = 0`: the regularity of `V_0` on `Ω_1^∼`, formed with the cubes of `𝗋_1`. The regularity of the data on `W⁺` (`CoreTerm.DataRegular`) does not contain
it, because `W⁺` is formed with the smaller cubes of `π_1`. -/
def CoreTerm.BareRegular [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G)
    (ε : ℝ) : Prop :=
  ∀ x ∈ t.history, t.testFunction c x ≠ 0 → ∀ p ∈ plaquettesIn (t.formation.stepSets 1 \ t.label.Ω 1), (plaqDev (t.data x).background p : ℝ) ≤ ε

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The boundary fields of a term are defined at its background** (Core, `def:boundary-field`, `def:density`(i), "the boundary fields of the background"):
for the numbers `K` of `thm:minimiser` and a block size `M_c` large for `K` there is an `ε₀ > 0`, depending on `L`, `G`, `K` and `M_c` only, such that the
boundary fields of a term with an axial background are defined at the background, if its data are regular on `W⁺` and its bare field is regular near
`Ω_1` with a constant `ε ≤ ε₀`. -/
theorem exists_isBoundaryDefined_background (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G), c.boundaryParams.r = r → c.boundaryParams.eMc = eMc →
      c.boundaryParams.M₁ = K.M₁ → c.a₀v = K.a₀v → c.a₁v = K.a₁v → ∀ {𝔱 : TransportRule G C.toScales}, t.HasAxialBackground c 𝔱 →
      t.label.toDomainSeq.ContainsLayerBlocks t.label.supportPlus →
      MinimalOrbit c.hr t.label.toDomainSeq t.label.supportPlus c.hG c.a₀v c.a₁v K.B₃ →
    ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ → (1 ≤ n → t.DataRegular c ε) → (1 ≤ n → t.BareRegular c ε) →
    ∀ x ∈ t.history, t.testFunction c x ≠ 0 → t.formation.IsBoundaryDefined c.boundaryParams (t.backgroundField x) := by
  intro K hK
  obtain ⟨eMc₀, H⟩ := exists_isBoundaryDefined hr hG L K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H eMc heMc
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hB : 0 < K.B₃ + 1 := by linarith only [K.one_le_B₃]
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 (one_pos.trans_le hN)
  have hq1 : 0 < 14 * N * (K.B₃ + 1) := by positivity
  have hq2 : 0 < 48 * (Real.sqrt N * (K.B₃ + 1)) := by positivity
  refine ⟨min K.a₁v (min (c₀ / (14 * N * (K.B₃ + 1))) (1 / (48 * (Real.sqrt N * (K.B₃ + 1))))),
    lt_min K.a₁v_pos (lt_min (div_pos hc₀ hq1) (div_pos one_pos hq2)), ?_⟩
  intro C hCL n t c hcr hce hcM hca₀ hca₁ 𝔱 hax hWL hO ε hε hεc hdat hbare x hx hx0
  have h1 : ε ≤ c.a₁v := (hεc.trans (min_le_left _ _)).trans_eq hca₁.symm
  have h2 := (le_div_iff₀ hq1).1 ((hεc.trans (min_le_right _ _)).trans (min_le_left _ _))
  have h3 := (le_div_iff₀ hq2).1 ((hεc.trans (min_le_right _ _)).trans (min_le_right _ _))
  have hB₃ : 0 ≤ K.B₃ * ε := mul_nonneg (zero_le_one.trans K.one_le_B₃) hε
  have hE : 0 ≤ 14 * N * (K.B₃ * ε + ε) := by positivity
  refine H hCL c.boundaryParams hcr hce hcM hca₀ hca₁ hE (le_trans (le_of_eq (by ring)) h2) t.formation fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [t.formation.stepSets_zero]
    refine ⟨fun j _ p hp => ?_, fun j _ b hb _ => ?_⟩
    · exact absurd ((mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self _ _ _)) (by simp)
    · obtain ⟨ν, hν⟩ := exists_ne b.1
      exact absurd (((mem_innerBondsIn.1 hb) ν hν).1 (mem_plaqCorners_self _ _ _)) (Finset.notMem_empty _)
  · have hn : 1 ≤ n := hi0.trans_le hi
    have hreg := hdat hn x hx hx0
    rw [t.backgroundField_eq, hax.background_eq_axialMinimiser hWL hO hn x]
    refine restrict_extend_mem_regularFields (hr := c.hr) c.hG hB₃ hε
      (axialMinimiser_mem_regularFields C.two_mul_L_le_mul_pow_eM hWL t.label.containsΩOneBonds_supportPlus hO hε h1 hreg)
      (isMinimal_axialMinimiser C.two_mul_L_le_mul_pow_eM hWL t.label.containsΩOneBonds_supportPlus hO (hε.trans h1) (hreg.mono h1)).1.2
      (fun y hy z hz => t.label.mem_supportPlus_of_touch hn hy hz) (fun p hp => ?_) (by
        rw [le_div_iff₀ (by norm_num)]
        exact le_trans (le_of_eq (by ring)) h3)
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · obtain rfl : i = 1 := by omega
      exact hbare hn x hx hx0 p hp
    · have h4 := (mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self _ _ _)
      exact absurd (t.formation.stepSets_subset_Ω_one hi2 (Finset.mem_sdiff.1 h4).1) (Finset.mem_sdiff.1 h4).2

end MinimiserConstants

end WilsonLoop

end CoreLean
