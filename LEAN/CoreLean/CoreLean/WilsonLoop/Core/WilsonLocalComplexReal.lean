module

public import CoreLean.WilsonLoop.Core.LastTestsSmall
public import CoreLean.WilsonLoop.Core.NearOldRegion
public import CoreLean.WilsonLoop.Core.ScalesPlaquetteFactor
public import CoreLean.WilsonLoop.Core.StageCubes
public import CoreLean.WilsonLoop.Core.WilsonBasePlaquettes

/-!
# The real configurations near the old region — `prop:wilson-local-complex`, Step 0

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) begins the proof of
`prop:wilson-local-complex` with the plaquettes of the configurations `c^{(m)}_X[V; f]` at a real
point in the domain `Y_h = W_h^{∼3}` of the old region of a small and old component `X`.  In the
units of the scale `h` they are at most `β_h + ω`, with
`β_h = (1 + κ_s) ε_h + C (ϑ L^{-N} + δ'_n + ∑_j δ'_j)`, by the test `χ_{h,1/2}` in `W_h^{∼2}` and by
the background of the box outside of it, and at `B' = 0`, `B_j = 0` they are at most
`C ϑ L^{-2N} + ω` away from `W_h^{∼2}`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_plaqDev_realLabelConfig_le`: **both bounds**,
  for every stage `m`.

## Implementation notes

* **The plaquettes of the first bound** are those of `Y_h` with no corner in `W_h^{∼1}`.  The Core
  claims the bound at the distance `½ σ`, `σ = M R_{h+1} a_{h+1}`, from `W_h`.  The set `W_h^{∼1}`
  contains the points within `σ` of `W_h`, and the test `f_{h,1/2}` of `def:box-fluctuation`(v) is
  the supremum over the plaquettes of `W_h^{∼2}` with no corner in `W_h^{∼1}`, so that it says
  nothing on the plaquettes between `½ σ` and `σ`.  For these the bound does not follow from the
  hypotheses of the proposition: the data in `W_h^{∼1}` are regular with the constant `a_⋆` only.
  For example take any admissible `F` and move its value at one bond `c₀` of `T^{(h)}` with both
  ends in `W_h^{∼1}`, at a distance of about `¾ σ` from `W_h`, by a multiple of `a_⋆`.  By the decay
  of `lem:two-minimisers`(ii) the tested plaquettes change by at most
  `C a_⋆ e^{-c L M R_{h+1}} (a₀/a_h)²`.  But a plaquette of the averages at `c₀` changes by a
  multiple of `a_⋆`, so that by `prop:regular-averages`(ii) a plaquette of the configuration near
  `c₀` is at least a constant times `a_⋆ (a₀/a_h)²` for one of the two fields, while `β_h + ω` tends
  to zero with the coupling.  The example concerns this step only, not the conclusion of the
  proposition.  The proof of the proposition here does not use the bound of the Core between `½ σ`
  and `σ`; see the upstream issue MathePhysics/4D_Wilson_Loop_RG#67.
* **The proof.**  In `W_h^{∼2}` the configuration of the last stage is compared with `U_{h,1/2}`
  (`LastStageNear.plaqDev_le`), at the plaquettes with a corner outside `W_h^{∼2}` with the
  background of the box (`LastStageReference.abs_plaqDev_sub_le`), both by `lem:two-minimisers`(ii),
  where the Core uses the fields of `eq:third-inside-bounds`.  The other stages follow by
  `Label.IsSmallOld.exists_abs_plaqDev_realLabelConfig_sub_le`, as in the Core.
* **The fields.**  The bounds are in terms of any bounds `δ_B ≤ δ'_n` of `B'` and `δ_j ≤ δ'_j` of
  the coordinates of the stages, so that the second bound of the Core is the case of `0`.
* **`lem:two-minimisers`(ii)** is the hypothesis `MinimiserConstants.TwoMinimisersComparison`.

## References

* Core, `prop:wilson-local-complex`, `def:box-fluctuation`(v), `lem:label-data-real`,
  `lem:two-minimisers`(ii), `prop:last-tests`, `prop:wilson-terms`, `prop:box-background`(iv).
-/

@[expose] public section

open Finset Filter Topology

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-- **`W_h^{∼3} ⊂ X^{∼-1}`**, with the operation of `𝗋_n` (Core, `lem:preparatory-geometry`(iv)). -/
theorem Label.IsSmallOld.oldNbhd_oldOrder_three_subset_componentInterior {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) : ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ ℓ.componentInterior X :=
  ((oldNbhd_mono (by norm_num)).trans (hX.sdiff_Ω _ le_rfl hX.oldOrder_lt).superset).trans
    (hX.unionSites_sdiff_Ω_subset_componentInterior hX.oldOrder_lt)

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ}
  {Q : LocalisedBackgroundConstants} {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **The plaquettes of the real configurations near the old region** (Core,
`prop:wilson-local-complex`, Step 0, for the plaquettes with no corner in `W_h^{∼1}`).  Let `K` and
`Kd` be numbers of `thm:minimiser` and `lem:support-moved-minimiser`, `c₉`, `B₈`, `c₁₀` numbers of
`prop:free-data` and `prop:box-general`, and let `lem:two-minimisers`(ii) hold at `Kd'`, `Q`.  There
are `a₀, δ > 0` and `C₀ ≥ 1`, and for every `a_⋆ ≤ a₀` numbers `0 < c₁₀' ≤ c₁₀` and `c_X > 0`, which
do not depend on `M`, the lattice, the label and the fields, with the following property.  Let `X`
be small and old, let `ε` satisfy `eq:box-general-smallness` with `c₁₀'`, and let the fields have
the bounds of `lem:label-data-real` (`IsRealFields`) and the size at most `c_X`.  Let
`‖B'‖_∞ ≤ δ_B ≤ δ'_n`, and let the coordinates of the stage of the scale `j` have the bound
`δ_j ≤ δ'_j`.  With `ω = a_⋆ e^{-δ L M R_{h+1}}`, for the data `W` of the last stage and every stage
`m`:

* if the test `f_{h,1/2}` is at most `β`, then the plaquettes `p` of `W_h^{∼3}` with no corner in
  `W_h^{∼1}` have
  `|c^{(m)}_X(∂p) - 1| ≤ (β + C₀ (M⁷ L^{-N} ε + δ_B + ω + ∑_{h + m ≤ j < n} δ_j)) (a₀/a_h)²`;
* the plaquettes `p` of `W_h^{∼3}` with a corner outside `W_h^{∼2}` have
  `|c^{(m)}_X(∂p) - 1| ≤ C₀ (M⁷ L^{-2N} ε + δ_B + ω + ∑_{h + m ≤ j < n} δ_j) (a₀/a_h)²`.

Where `χ_{h,1/2}(F) ≠ 0`, `β = ½ (1 + κ_s) ε_h` (`Label.boxHalfTest_le_half_of_softChi_ne_zero`).
The Core claims the first bound also for plaquettes with a corner in `W_h^{∼1}`, at the distance
`½ M R_{h+1} a_{h+1}` from `W_h`; see the implementation notes. -/
theorem HasSupportMovedMinimiser.exists_plaqDev_realLabelConfig_le (hL28 : 28 ≤ L)
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ a₀ δ C₀ : ℝ, 0 < a₀ ∧ 0 < δ ∧ 1 ≤ C₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
        𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F B' B →
      ∃ W : Data G C.toScales,
        W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B' F.toComplex ∧
        ∀ (δB : ℝ) (δs : ℕ → ℝ), 0 ≤ δB → δB ≤ P.δ' n →
          (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, ‖B' i b‖ ≤ δB) →
          (∀ m hm, ‖B.toForms m hm‖ ≤ δs (P.oldOrder n + m)) →
          (∀ j, P.oldOrder n ≤ j → j < n → δs j ≤ P.δ' j) →
        ∀ m, P.oldOrder n + m ≤ n →
          (∀ β : ℝ, 0 ≤ β → ℓ.boxHalfTest P X 𝔫 F ≤ ENNReal.ofReal β →
            ∀ p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1),
              (plaqDev ((hX.realLabelConfig hL 𝔫 W B m).extend 1) p : ℝ) ≤
                (β + C₀ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε + δB +
                  P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) +
                    ∑ j ∈ Ico (P.oldOrder n + m) n, δs j)) *
                  (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2) ∧
          ∀ p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3),
            ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2 →
              (plaqDev ((hX.realLabelConfig hL 𝔫 W B m).extend 1) p : ℝ) ≤
                C₀ * ((C.M : ℝ) ^ 7 * (((C.L : ℝ) ^ P.depth)⁻¹) ^ 2 * ε + δB +
                  P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) +
                    ∑ j ∈ Ico (P.oldOrder n + m) n, δs j) *
                  (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2 := by
  obtain ⟨Cs, cs, hs⟩ := exists_isAxialStraightConstants hr hG
  obtain ⟨a₁, δ₁, ha₁, hδ₁, Hreg⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  obtain ⟨c₂, C₁, hc₂, -, hC₁, Href⟩ :=
    hS.exists_lastStageReference_of_isRealFields hL28 hK hMc hc hb
  obtain ⟨c₃, A, hc₃, hA, Hstage⟩ :=
    Label.IsSmallOld.exists_abs_plaqDev_realLabelConfig_sub_le hr hG L
  obtain ⟨a₂, s, ha₂, hs₀, hsmall⟩ := K.exists_forall_isLastStageSmall hs Kd' Q eMc
  have hB₃ := K.B₃_pos
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  have hCs : 0 < Cs := zero_lt_one.trans_le hs.one_le
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hCc := Q.Cc_nonneg
  have hδ₂ := Q.δ₂_pos
  have hQs : 0 < 8 * Q.Cs * K.B₃ * Q.aCirc := by
    have := Q.Cs_pos; have := Q.aCirc_pos; positivity
  have ha₁v := K.a₁v_pos
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set D := 1 + C₁ + Cs * K.B₃ with hD
  refine ⟨min (min a₁ a₂) (min (K.a₁v / 2) (c₃ / (2 * K.B₃))), min δ₁ (Q.δ₂ / (4 * L)),
    K.B₃ * B₈ + 60 * Q.Cc * D + 10 * Q.Cc * A + 1, by positivity, by positivity,
    le_add_of_nonneg_left (by positivity), fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨⟨haa₁, haa₂⟩, haa₃, haa₄⟩ := haa
  rw [le_div_iff₀ (by positivity)] at haa₄
  obtain ⟨c₁, cX, hc₁, hle, hcX, Hreg⟩ := Hreg a ha haa₁
  obtain ⟨c₄, hc₄, Href⟩ := Href a ha
  obtain ⟨c, hc₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <|
      (eventually_const_mul_le_nhdsGT_zero 1 hcX).and <|
      (eventually_const_mul_le_nhdsGT_zero 1 hc₄).and <|
      (eventually_const_mul_le_nhdsGT_zero (2 * (1 + C₁)) hs₀).and <|
      (eventually_const_mul_le_nhdsGT_zero B₈ (by positivity : 0 < 2 * a)).and <|
      (eventually_const_mul_le_nhdsGT_zero 1 hc₃).and <|
      (eventually_const_mul_le_nhdsGT_zero A hQs).and <|
      (eventually_const_mul_le_nhdsGT_zero (2 * C₁) (by positivity : 0 < Cs * (K.B₃ * a)))).exists
  rw [one_mul] at h₁ h₂ h₅
  refine ⟨min c₁ c₂, c, lt_min hc₁ hc₂, (min_le_left _ _).trans hle, hc₀, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V F B' B hF
  obtain ⟨W, hW, hWreg⟩ := Hreg C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε
    (h16.trans (by linarith [min_le_left c₁ c₂])) (h5.trans (by linarith [min_le_left c₁ c₂]))
    ((Label.labelDataSize_antitone (min_le_left _ _)).trans (hsize.trans h₁)) R V F B' B hF
  obtain ⟨hs7, hsn, hsj⟩ := Label.le_of_labelDataSize_le hε.le hsize
  obtain ⟨W', hW', Hr⟩ := Href C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε
    (h16.trans (by linarith [min_le_right c₁ c₂])) (h5.trans (by linarith [min_le_right c₁ c₂]))
    (hs7.trans h₂) (hsn.trans h₂) R V F B' B hF
  obtain rfl : W = W' := Data.toComplex_injective (hW.trans hW'.symm)
  refine ⟨W, hW, fun δB δs hδB hδBn hbox hB hδs m hm ↦ ?_⟩
  have Hr := Hr.of_box_le hδB hbox
  subst hPa
  -- the numbers
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have h6 : (C.M : ℝ) ^ 6 * ε ≤ (C.M : ℝ) ^ 7 * ε :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le
  set x := (C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε with hx
  have hx₀ : 0 ≤ x := by positivity
  have hxc : x ≤ c := (C.toScales.mul_inv_pow_mul_le (by positivity) hε.le _).trans hs7
  have hδBc : δB ≤ c := hδBn.trans hsn
  have hC₁x := mul_le_mul_of_nonneg_left hxc hC₁
  have hC₁x₀ := mul_nonneg hC₁ hx₀
  have hα : K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε ≤ 2 * K.B₃ * P.aStar := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h6.trans hs7) hB₈.le) hB₃.le
    have := mul_le_mul_of_nonneg_left h₄ hB₃.le
    linarith
  have hsm := hsmall ha.le haa₂ hα (δ := δB) (ϑ := C₁ * x) (by linarith) (by linarith)
  have hsm' := hsmall ha.le haa₂ (α := K.B₃ * P.aStar) (δ := 2 * (δB + C₁ * x)) (ϑ := 0)
    (by linarith [mul_pos hB₃ ha]) (by linarith) hs₀.le
  -- the exponentials
  set E := Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))) with hE
  set e := Real.exp (-(min δ₁ (Q.δ₂ / (4 * L)) * (C.L * C.M * C.R (P.oldOrder n + 1)))) with he
  have hE₀ : 0 ≤ E := (Real.exp_pos _).le
  have hE₁ : E ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hEe : E ≤ e := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hR : (C.R (P.oldOrder n + 1) : ℝ) ≤ C.R (P.oldOrder n) := by
      exact_mod_cast C.R_anti (Nat.le_succ _) (hX.oldOrder_lt.trans_le ℓ.ord_le)
    calc _ ≤ Q.δ₂ / (4 * L) * (C.L * C.M * C.R (P.oldOrder n + 1)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n + 1)) := by
          rw [h𝔫.L_eq]
          field_simp
      _ ≤ _ := by gcongr
  have hae := mul_le_mul_of_nonneg_left hEe (by positivity : 0 ≤ Cs * K.B₃ * P.aStar)
  have hae₀ : 0 ≤ P.aStar * e := mul_nonneg ha.le (Real.exp_pos _).le
  have hCsB : 0 ≤ Cs * K.B₃ := by positivity
  have hsum : 0 ≤ ∑ j ∈ Ico (P.oldOrder n + m) n, δs j := sum_nonneg fun j hj ↦ by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans (mem_Ico.1 hj).1)
    exact (norm_nonneg _).trans (hB l (mem_Ico.1 hj).2)
  -- the stages
  have hstage := Hstage hQ h𝔫 hX hL (W := W) (B := B) (a := 2 * P.aStar) (δ := δs)
    (by positivity) (by linarith) (by linarith)
    ((show K.B₃ * (2 * P.aStar) = 2 * K.B₃ * P.aStar by ring) ▸ hsm.isOperationClass) hB
    (fun j hj hjn ↦ by
      have := (hδs j hj hjn).trans (hsj j hj hjn)
      exact ⟨this.trans h₅, (mul_le_mul_of_nonneg_left this hA₀.le).trans h₆⟩) hWreg m hm
  rw [hX.realLabelConfig_depth hL 𝔫] at hstage
  have hrest := SupportField.restrict_extend (1 : GField G C.size)
    (hX.localMinimiser hL 𝔫 P.depth W)
  have hW₃ := hX.oldNbhd_oldOrder_three_subset_unionSites
  have hΩ := hX.stageLocalSeq_Ω_eq_depth hL 𝔫 (Nat.le_add_right (P.oldOrder n) m)
    hX.oldOrder_lt.le
  have hlayer := (hX.oldNbhd_sdiff_subset_stageLocalSeq_depth_Ω hL 𝔫).trans sdiff_subset
  -- the plaquettes with a corner outside `W_h^{∼2}`
  have haway : ∀ p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3),
      ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2 →
        (plaqDev ((hX.realLabelConfig hL 𝔫 W B m).extend 1) p : ℝ) ≤
          (K.B₃ * B₈ + 60 * Q.Cc * D + 10 * Q.Cc * A + 1) *
            ((C.M : ℝ) ^ 7 * (((C.L : ℝ) ^ P.depth)⁻¹) ^ 2 * ε + δB + P.aStar * e +
              ∑ j ∈ Ico (P.oldOrder n + m) n, δs j) *
            (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2 := by
    intro p hp hp₂
    obtain ⟨hp', hp₃⟩ := mem_plaquettesIn.1 hp
    have hpX : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) := plaquettesIn_mono hW₃ hp
    have hpS := hp₃.trans hX.oldNbhd_oldOrder_three_subset_componentInterior
    have hpΩ : plaqCorners p.1 p.2.1 p.2.2 ⊆
        (hX.stageLocalSeq hL 𝔫 P.depth).Ω (P.oldOrder n) := fun z hz ↦
      hlayer (mem_sdiff.2 ⟨hp₃ hz, mem_compl.1 (hX.siteNbhd_compl_oldNbhd_two_subset
        (Label.IsSmallOld.plaqCorners_subset_siteNbhd_compl_oldNbhd hp'.ne hp₂ hz))⟩)
    have k₁ := (abs_le.1 (hstage p hpX _ (hpΩ.trans hΩ.superset))).2
    have k₂ := (abs_le.1 (Hr.abs_plaqDev_sub_le h𝔫 h𝔱 hQ hs hsm hrest hpX hp₂
      (hX.plaqCorners_subset_boxHoleSeq_Ω hL 𝔫 hp'.ne hpS hp₂ hX.oldOrder_lt.le hpΩ))).2
    have k₃ := Hr.plaqDev_reference_le hpS
    have hdep : n - P.oldOrder n = P.depth := by
      have := hX.isActive.depth_lt
      unfold OperationParams.oldOrder
      omega
    rw [C.toScales.spacing_zero_div_sq_eq_pow_mul hX.oldOrder_lt.le, hdep, ← mul_assoc] at k₃
    have k₄ : K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε * (((C.L : ℝ) ^ 2)⁻¹) ^ P.depth ≤
        K.B₃ * B₈ * ((C.M : ℝ) ^ 7 * (((C.L : ℝ) ^ P.depth)⁻¹) ^ 2 * ε) := by
      have h : (((C.L : ℝ) ^ 2)⁻¹) ^ P.depth = (((C.L : ℝ) ^ P.depth)⁻¹) ^ 2 := by
        rw [inv_pow, inv_pow, pow_right_comm]
      rw [h]
      have := mul_le_mul_of_nonneg_left h6
        (by positivity : 0 ≤ K.B₃ * B₈ * (((C.L : ℝ) ^ P.depth)⁻¹) ^ 2)
      linarith
    have k₅ : δB + E * (2 * (Cs * (K.B₃ * (2 * P.aStar)) + δB + 2 * (C₁ * x))) ≤
        6 * D * (δB + P.aStar * e) := by
      have t₁ := mul_le_mul_of_nonneg_left (by linarith : 2 * (Cs * (K.B₃ * (2 * P.aStar)) + δB +
        2 * (C₁ * x)) ≤ 6 * (Cs * K.B₃ * P.aStar) + 2 * δB) hE₀
      have t₂ := mul_le_of_le_one_left hδB hE₁
      have t₃ : 0 ≤ C₁ * (δB + P.aStar * e) + Cs * K.B₃ * δB + P.aStar * e := by positivity
      rw [hD]
      linarith
    have k₆ := mul_le_mul_of_nonneg_left k₅ (by positivity : 0 ≤ 10 * Q.Cc)
    set y := (C.M : ℝ) ^ 7 * (((C.L : ℝ) ^ P.depth)⁻¹) ^ 2 * ε with hy
    have hy₀ : 0 ≤ y := by positivity
    have k₇ : K.B₃ * B₈ * y + 10 * Q.Cc * (6 * D * (δB + P.aStar * e)) +
        10 * Q.Cc * A * ∑ j ∈ Ico (P.oldOrder n + m) n, δs j ≤
          (K.B₃ * B₈ + 60 * Q.Cc * D + 10 * Q.Cc * A + 1) *
            (y + δB + P.aStar * e + ∑ j ∈ Ico (P.oldOrder n + m) n, δs j) := by
      generalize ∑ j ∈ Ico (P.oldOrder n + m) n, δs j = S at hsum
      have : 0 ≤ (60 * Q.Cc * D + 10 * Q.Cc * A + 1) * y +
          (K.B₃ * B₈ + 10 * Q.Cc * A + 1) * (δB + P.aStar * e) +
          (K.B₃ * B₈ + 60 * Q.Cc * D + 1) * S := by positivity
      linarith
    have key := mul_le_mul_of_nonneg_right ((add_le_add_left (add_le_add k₄ k₆) _).trans k₇)
      (sq_nonneg (C.spacing 0 / C.spacing (P.oldOrder n)))
    linarith
  refine ⟨fun β hβ htest p hp ↦ ?_, haway⟩
  obtain ⟨hp', hpA⟩ := mem_plaquettesIn.1 hp
  have hsp := sq_nonneg (C.spacing 0 / C.spacing (P.oldOrder n))
  by_cases hp₂ : plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2
  swap
  · refine (haway p (plaquettesIn_mono sdiff_subset hp) hp₂).trans
      (mul_le_mul_of_nonneg_right ?_ hsp)
    refine le_add_of_nonneg_of_le hβ (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hL₁ : ((C.L : ℝ) ^ P.depth)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast C.L_pos))
    have : (((C.L : ℝ) ^ P.depth)⁻¹) ^ 2 ≤ ((C.L : ℝ) ^ P.depth)⁻¹ :=
      pow_le_of_le_one (by positivity) hL₁ two_ne_zero
    rw [hx]
    gcongr
  -- the plaquettes of `W_h^{∼2} \ W_h^{∼1}`
  have hnear := (Hr.lastStageNear P.aStar_pos.le hF.isRegularData
    fun i hi b hb hbW ↦ hX.eq_of_toComplex_eq_lastStageData hW hb hbW).plaqDev_le h𝔫 h𝔱 hQ hs
      (by linarith) hsm' hrest hβ htest (p := p)
      (mem_plaquettesIn.2 ⟨hp', fun z hz ↦ mem_sdiff.2 ⟨hp₂ hz, (mem_sdiff.1 (hpA hz)).2⟩⟩)
  have k₁ := (abs_le.1 (hstage p (plaquettesIn_mono (sdiff_subset.trans hW₃) hp) _
    ((hpA.trans hlayer).trans hΩ.superset))).2
  have k₅ : 2 * (δB + C₁ * x) + E * (2 * (Cs * (K.B₃ * (2 * P.aStar)) + 2 * (δB + C₁ * x))) ≤
      6 * D * (x + δB + P.aStar * e) := by
    have t₂ := mul_le_of_le_one_left (by positivity : 0 ≤ 4 * (δB + C₁ * x)) hE₁
    have t₃ : 0 ≤ C₁ * (δB + P.aStar * e) + Cs * K.B₃ * (x + δB) + x + P.aStar * e := by positivity
    have t₄ : 0 ≤ Cs * K.B₃ * (P.aStar * e) := by positivity
    rw [hD]
    linarith
  have k₆ := mul_le_mul_of_nonneg_left k₅ (by positivity : 0 ≤ 10 * Q.Cc)
  have k₇ : 10 * Q.Cc * (6 * D * (x + δB + P.aStar * e)) +
      10 * Q.Cc * A * ∑ j ∈ Ico (P.oldOrder n + m) n, δs j ≤
        (K.B₃ * B₈ + 60 * Q.Cc * D + 10 * Q.Cc * A + 1) *
          (x + δB + P.aStar * e + ∑ j ∈ Ico (P.oldOrder n + m) n, δs j) := by
    generalize ∑ j ∈ Ico (P.oldOrder n + m) n, δs j = S at hsum
    have : 0 ≤ (K.B₃ * B₈ + 10 * Q.Cc * A + 1) * (x + δB + P.aStar * e) +
        (K.B₃ * B₈ + 60 * Q.Cc * D + 1) * S := by positivity
    linarith
  have key := mul_le_mul_of_nonneg_right ((add_le_add_left k₆ _).trans k₇) hsp
  linarith

end CoreLean.WilsonLoop
