module

public import CoreLean.WilsonLoop.Core.BoxChartCritical
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined
public import CoreLean.WilsonLoop.Core.FreeActionBase
public import CoreLean.WilsonLoop.Core.LastStageReference
public import CoreLean.WilsonLoop.Core.WilsonTerms

/-!
# The first order of the action at the background of the box, for a component of a label

Claim A in the proof of `prop:wilson-terms` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) for a small and old component `X` of a label: the
background `U^♮_0 = (U^r_0)^{u₀}` of the box, in any gauge which is `1` off `Λ_X`, is with its
averages a base of the background field of the sequence `{Ω^X_i}` of the last stage, and for the
part `K^♮` of the first order in a field `B'` on `𝐁_0` with values in `𝔤`
`d/dt A_X(e^{ia₀tK^♮}U^♮_0)|_{t=0} = 0`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_layerBonds_stageLocalSeq`: off `Λ_X` the bonds of the
  layers of the minimal sequence of `X` are bonds of the layers of `{Ω^X_i}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.lieRows_boxLieField`: the rows of `B'`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.isSupportBackgroundBase_of_isMinimal`: the bases of
  the background field in the setting of the tests.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_fderiv_action_boxFieldRows_eq_zero`: Claim A.

## References

* Core, `prop:wilson-terms` (step (5b), Claim A), `prop:box-general`(i), `prop:comparison`(i),
  `lem:support-moved-minimiser`, `def:successive-sequences`(iii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup SequenceIndex RetainedVariational

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- `Ω^X_i ⊆ Ω_i(X)` for all `i` (Core, `def:successive-sequences`(iii)). -/
theorem stageLocalSeq_Ω_subset_freeSeq_Ω (m i : ℕ) : (hX.stageLocalSeq hL 𝔫 m).Ω i ⊆
    (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω i :=
  fun _ h ↦ (mem_inter.1 h).2

/-- **Off `Λ_X` the bonds of the layers of the minimal sequence of `X` are bonds of the layers of
the last sequence** (Core, the proof of `prop:wilson-terms`, Claim A: "it is a bond of the layer of
the same scale of `{Ω^X_i}`"): there `Ω^X_i = Ω_i(X)` for `i ≤ n`.  The converse of
`mem_layerBonds_freeSeq`. -/
theorem mem_layerBonds_stageLocalSeq {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X))
    (hbΛ : b ∉ C.bondsMeeting i hi (ℓ.treatedBox P X)) :
    b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi := by
  have hin := CubeTestParams.le_of_mem_layerBonds_freeSeq hb
  obtain ⟨hx₁, hx₂⟩ := Scales.mem_bondsWithin.1 hbX
  obtain ⟨hΛ₁, hΛ₂⟩ := not_or.1 (mt Scales.mem_bondsMeeting.2 hbΛ)
  have key {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X)
      (hΛ : x ∉ ℓ.treatedBox P X)
      (h : x ∈ (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω i) :
      x ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω i := by
    refine mem_inter.2 ⟨?_, h⟩
    rw [stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le]
    exact not_not.1 (mt (hX.mem_treatedBox_of_notMem_reducedΩ hin hx) hΛ)
  obtain ⟨h, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
  have hsub := hX.stageLocalSeq_Ω_subset_freeSeq_Ω hL 𝔫 P.depth (i + 1)
  exact (DomainSeq.mem_layerBonds _).2 ⟨h.imp (key hx₁ hΛ₁) (key hx₂ hΛ₂),
    fun h ↦ h₁ (hsub h), fun h ↦ h₂ (hsub h)⟩

/-- **The rows of `B'`** (Core, `prop:wilson-terms`): for `B'` with values in `𝔤` on `𝐁_0`, the rows
`boxFieldRows` are those of the field `boxLieField` with values in `𝔤`. -/
theorem lieRows_boxLieField [CompactSpace G.carrier] {P : ROperationParams}
    (hX : ℓ.IsSmallOld P.toOperationParams X) {hG : G.LieInput}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat}
    (hB : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie) :
    (hX.stageLocalSeq hL 𝔫 P.depth).lieRows hG (hX.boxLieField hL hG B') =
      hX.boxFieldRows hL 𝔫 B' := by
  rw [DomainSeq.lieRows_eq_matRows, boxFieldRows]
  congr 1
  funext i b
  split_ifs with h
  · exact hX.val_boxLieField hL h.2 (hB i h.1 b h.2)
  · rw [boxLieField, dite_eq_right fun h' ↦ h h'.1, map_zero]

/-- **The bonds of `𝐁_0` belong to the layers from `h` on** (Core, `def:box-fluctuation`(iii)): the
layers below `h` lie in `W_h`. -/
theorem oldOrder_le_of_mem_boxBonds {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ hX.boxBonds hL i hi) : P.oldOrder n ≤ i := by
  obtain ⟨h₁, h₂, -⟩ := (hX.mem_boxBonds hL).1 hb
  have hN := hX.isActive.depth_lt
  rw [DomainSeq.mem_layerBonds, stageSeq_Ω, stageΩ_depth hN.le, stageΩ_depth hN.le] at h₁
  by_contra hlt
  rw [reducedΩ_of_le_oldOrder (by omega : i + 1 ≤ P.oldOrder n)] at h₁
  have key {x : Site C.size} (hx : x ∉ ℓ.Ω (i + 1)) (hx' : x ∈ ℓ.treatedBoxShell P X) : False := by
    obtain ⟨hx₁, hx₂⟩ := mem_sdiff.1 hx'
    exact hx₂ (oldNbhd_mono (Nat.zero_le 1) (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2
      ⟨hX.treatedBox_subset_unionSites hx₁, fun h ↦ hx (ℓ.toDomainSeq.Ω_anti (by omega) h)⟩)))
  exact (Scales.mem_bondsMeeting.1 h₂).elim (key h₁.2.1) (key h₁.2.2)

end Label.IsSmallOld

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}

/-- **A base of the background field in the setting of the tests** (Core,
`lem:support-moved-minimiser`, `thm:background-field` with `thm:support`): on a support `W` of a
sequence with a block size of at least `M_c`, a continuation `U₀` of a minimal configuration for
data `V₀` which are regular with the constant `ε`, `C'_d ε ≤ a^v_1`, is with `V₀` a base of the
background field, with the radius `C_d ε` and the bound `B₆`. -/
theorem HasSupportMovedMinimiser.isSupportBackgroundBase_of_isMinimal
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {C : CubeSystem}
    {H : HistoryTests C G} (hH : H.MinimiserSetting K hr hG eMc) {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq C.toScales e he R} (hle : eMc ≤ e) (hR : 27 ≤ R)
    (W : D.Support K.eM₁ hH.eM₁_le K.R₂) {V₀ : Data G C.toScales} {U₀ : GField G C.size} {ε : ℝ}
    (hε : 0 ≤ ε) (hε' : Kd.Cd' * ε ≤ K.a₁v) (hV₀ : IsRegularData H.cubeTest.hr D W.sites V₀ ε)
    (hU₀ : IsMinimal H.cubeTest.hr D W.sites H.cubeTest.hG H.cubeTest.a₀v V₀
      (SupportField.restrict W.sites U₀)) :
    D.IsSupportBackgroundBase H.cubeTest.hG W.sites H.cubeTest.a₀v V₀ U₀ (Kd.Cd * ε) Kd.B₆ := by
  have hfits := hH.fits hle (by omega) D
  obtain rfl := hH.L_eq
  obtain rfl := hH.r_eq
  rw [hH.a₀v_eq] at hU₀ ⊢
  exact hS _ hfits hH.eM₁_le W (hMc.trans (Nat.pow_le_pow_right C.L_pos hle)) hR _ _ ε hε hε' hV₀
    hU₀ _ rfl

variable {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **The action has no first order at the background of the box of a component** (Core,
`prop:wilson-terms`, step (5b), Claim A).  Let `K` and `Kd` be numbers of `thm:minimiser` and
`lem:support-moved-minimiser`, and `c₉`, `B₈`, `c₁₀` numbers of `prop:free-data` and
`prop:box-general`.  There is `0 < c₁₀' ≤ c₁₀`, which depends on none of `M`, the lattice, the label
and the fields, with the following property.  Let `X` be small and old, let `ε` satisfy
`eq:box-general-smallness` with `c₁₀'`, let the plaquettes of `V` in `X` be at most `ε`, and let
`U^♮_0 = F^u` for a continuation `F` of `U^r_0` and a gauge transformation `u` which is `1` off
`Λ_X`; the Core's `u` is the `u₀` of `prop:box-general`(iii).  With `α = B₃B₈M⁶ε` and a number
`a ≥ 2L²α`, `C'_d a ≤ a^v_1`:

* `U^♮_0` is in `𝔘(α)` on the support `X ∩ W⁺`, for the sequence `{Ω^X_i}` of the last stage;
* `U^♮_0` is with its averages `V^♮` a base of the background field of `{Ω^X_i}` there, with the
  radius `C_d a` and the bound `B₆`, at which the gauged move of the base is analytic
  (`DomainSeq.IsComplexAxialMinimiserDefined`);
* for every `B'` on `𝐁_0` with values in `𝔤`, `d/dt A(e^{ia₀tK^♮}U^♮_0)|_{t=0} = 0` for
  the action of the support, where
  `K^♮` is the part of the first order at this base for the rows of `B'`. -/
theorem HasSupportMovedMinimiser.exists_fderiv_action_boxFieldRows_eq_zero
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ c₁₀' : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X),
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (F : GField G C.size),
      SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) F =
        ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V →
      ∀ u : Site C.size → G.carrier, (∀ x ∉ ℓ.treatedBox P.toOperationParams X, u x = 1) →
      SupportField.restrict (ℓ.componentSupport X) (F.gauge u) ∈
          regularFields (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
            𝔫.cubeTest.hG (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) ∧
        ∀ a : ℝ, 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε)) ≤ a → Kd.Cd' * a ≤ K.a₁v →
          (hX.stageLocalSeq hL 𝔫 P.depth).IsComplexAxialMinimiserDefined 𝔫.cubeTest.hG
              (ℓ.componentSupport X) 𝔫.cubeTest.a₀v
              (Data.averages 𝔫.cubeTest.hr (F.gauge u)) (F.gauge u) (Kd.Cd * a) Kd.B₆
              ((Data.averages 𝔫.cubeTest.hr (F.gauge u)).toLayer _) ∧
            ∀ B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat,
              (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie) →
              (hX.stageLocalSeq hL 𝔫 P.depth).actionFirstOrder 𝔫.cubeTest.hG
                (ℓ.componentSupport X) (Data.averages 𝔫.cubeTest.hr (F.gauge u))
                (F.gauge u) (Kd.Cd * a) Kd.B₆ 1 (hX.boxFieldRows hL 𝔫 B') = 0 := by
  obtain ⟨c₁, hc₁, hA⟩ :=
    CubeTestParams.exists_fderiv_action_supportBackgroundDeriv_eq_zero (N := N) hr L
  obtain ⟨c₂, hc₂, hdef⟩ := DomainSeq.exists_isComplexAxialMinimiserDefined (N := N) hG L
  have hL₀ : 0 < L := K.L_pos
  have hB₃ := K.B₃_pos
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  have ha₁ := K.a₁v_pos
  have ha₀ := K.a₀v_pos
  have hreg := regAvgSmallConst_pos G hr.pos hL₀
  have hCd := Kd.one_le_Cd
  have hCd' := Kd.one_add_four_mul_Cd_le
  have hCd₀ : 0 < Kd.Cd' := by linarith
  obtain ⟨c', D, hc'₀, hle, hsmall⟩ :=
    hb.exists_small hc.one_le (c := K.a₁v / (2 * Kd.Cd')) (by positivity)
  set c := min (min c₁ c₂) (min (K.a₀v / 2) (regAvgSmallConst G r L / L ^ 2)) with hcdef
  refine ⟨min c' (c / (5 * (K.B₃ * B₈))), by positivity, (min_le_left _ _).trans hle, ?_⟩
  intro C hL 𝔫 h𝔫 n ℓ P X hX ε hε h16 h5 V hV R F hF u hu
  have hle₁ : min c' (c / (5 * (K.B₃ * B₈))) ≤ c' := min_le_left _ _
  have hle₂ : min c' (c / (5 * (K.B₃ * B₈))) * (5 * (K.B₃ * B₈)) ≤ c :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  -- the smallness of `α = B₃ B₈ M⁶ ε`
  set α := K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε with hα
  have hα₀ : 0 < α := by positivity
  have hαc : α ≤ c := by
    have h6 : (C.M : ℝ) ^ 6 * ε ≤ 5 * min c' (c / (5 * (K.B₃ * B₈))) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le).trans h16
    calc α = K.B₃ * B₈ * ((C.M : ℝ) ^ 6 * ε) := by rw [hα]; ring
      _ ≤ K.B₃ * B₈ * (5 * min c' (c / (5 * (K.B₃ * B₈)))) := by gcongr
      _ ≤ c := by linarith
  simp only [hcdef, le_min_iff] at hαc
  obtain ⟨⟨hαc₁, hαc₂⟩, hαa, hαr⟩ := hαc
  rw [le_div_iff₀ (by positivity)] at hαr
  have hαr' : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L := by
    rw [h𝔫.r_eq, h𝔫.L_eq]
    linarith
  -- `prop:box-general`(i)
  obtain ⟨εp, _, _, hprop, hεp, -⟩ := hsmall C h𝔫.L_eq h𝔫.eMc_le_mT h𝔫.eMc_le_eM₂ 𝔫.𝔱 n ℓ
    P.toOperationParams X hX ε hε (h16.trans (by linarith)) (h5.trans (by linarith)) V hV
  have hbox := hb.property C h𝔫.L_eq h𝔫.eMc_le_mT h𝔫.eMc_le_eM₂ 𝔫.𝔱 n ℓ P.toOperationParams X hX
    ε hε (h16.trans (by linarith)) (h5.trans (by linarith)) V hV
  have hplaq := hprop.plaqSmallOn R.perm fun μ ↦ decide (R.sign μ = 1)
  have hregF := hbox.mem_regularFields R.perm fun μ ↦ decide (R.sign μ = 1)
  have hback := hbox.hasBoxBackground_of_isFreeDataRegion hX.isFreeDataRegion
    (LatticeSymm.ofSignedPerm R)
  rw [← h𝔫.cubeTest_eq] at hplaq hregF hback
  have hεp₁ : Kd.Cd' * (K.a₁v / (2 * Kd.Cd')) = K.a₁v / 2 := by field_simp
  have hεp₂ : K.a₁v / (2 * Kd.Cd') ≤ K.a₁v / 2 := by
    rw [← hεp₁]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hR := hX.isFreeDataRegion
  have H := h𝔫.minimiserHyp_freeSeq ℓ.ord_le (CubeGrid.isUnion_unionSites X)
  have H' := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
  have hΩ := hX.stageLocalSeq_Ω_subset_freeSeq_Ω hL 𝔫 P.depth
  have hd : 𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.boxBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V) :=
    hR.isFreeDefined_of_plaqSmallOn H.toMinimiserUniquenessHyp hplaq
      (by rw [h𝔫.a₁v_eq]; linarith)
  -- the least action is differentiable at `V^r_Λ`
  have hdiff : 𝔫.cubeTest.IsFreeActionDifferentiableAt 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V) := by
    refine hR.isFreeActionDifferentiableAt H hplaq (by rw [h𝔫.a₁v_eq]; linarith)
      (hS.isSupportBackgroundBase_of_isMinimal hMc h𝔫 h𝔫.eMc_eq.ge le_rfl
        (𝔫.cubeTest.freeSeqSupport (heM₁ := h𝔫.eM₁_le) K.R₂_pos h𝔫.cubeTest_M₁_pos ?_ ?_
          (CubeGrid.isUnion_unionSites X))
        (ε := K.a₁v / (2 * Kd.Cd')) (U₀ := F) (by positivity) (by linarith) ?_ ?_) (by positivity)
    · rw [h𝔫.eMc_eq]
      exact (congrArg _ (by rw [h𝔫.L_eq]; rfl)).trans_le h𝔫.R₂_mul_M₁_le
    · rw [h𝔫.eMc_eq]
      exact h𝔫.eMc_le_eM₂
    · exact (hR.isRegularData_freeSeq _ hplaq).mono hεp
    · rw [CubeTestParams.freeSeqSupport_sites, hF]
      exact (CubeTestParams.freeMinimiser_spec hd).1
  -- `U^♮_0` in `𝔘_X(α)`, critical for its averages
  have hregu : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) (F.gauge u) ∈
      regularFields (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG α := by
    rw [SupportField.restrict_gauge, hF]
    exact gauge_mem_regularFields hregF _
  have hregu' := regularFields_subset_of_Ω_subset hΩ
    (restrict_mem_regularFields_of_subset (ℓ.componentSupport_subset X) hregu)
  refine ⟨hregu', fun a ha haK ↦ ?_⟩
  have ha₂ : 0 < a := lt_of_lt_of_le (by have := C.L_pos; positivity) ha
  have hav : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) (Data.averages 𝔫.cubeTest.hr (F.gauge u)) a := by
    have := isRegularData_averages_extend_of_mem_regularFields 𝔫.cubeTest.hr
      (hX.stageLocalSeq hL 𝔫 P.depth) H'.two_mul_L_le H'.hasCollar _ hΩ
        (ℓ.componentSupport_subset X) 𝔫.cubeTest.hG
        hα₀.le hαr' hregu (F.gauge u)
    rw [SupportField.extend_restrict] at this
    exact this.mono ha
  have hmin : IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v
      (Data.averages 𝔫.cubeTest.hr (F.gauge u)) (SupportField.restrict _ (F.gauge u)) :=
    H'.minimalOrbit.isMinimal_of_isCritical H'.two_mul_L_le H'.containsLayerBlocks ha₂.le
      (by rw [h𝔫.a₁v_eq]; nlinarith) hav
      ((hd.isCritical_averages_gauge H hF u).restrict_averages_of_Ω_subset hΩ H.two_mul_L_le
        H'.two_mul_L_le H.hasCollar H'.hasCollar (ℓ.componentSupport_subset X))
  have hbase := hS.isSupportBackgroundBase_of_isMinimal hMc h𝔫 h𝔫.eMc_eq.ge le_rfl
    (h𝔫.stageSupport hX hL P.depth) ha₂.le haK hav hmin
  have hinv (c : LBond (hX.stageLocalSeq hL 𝔫 P.depth).toSeqDom) :
      (Data.averages 𝔫.cubeTest.hr (F.gauge u)).toLayer _ c *
        ((Data.averages 𝔫.cubeTest.hr (F.gauge u)).toLayer _ c)⁻¹ = 1 := mul_inv_cancel _
  have hdefd := hdef h𝔫.L_eq _ H'.two_mul_L_le _ H'.hasCollar _ _ _ _ _ hbase α hα₀.le hαc₂ hregu' _
    (fun c ↦ by
      rw [hinv, Units.val_one, sub_self, norm_zero]
      exact one_pos)
    (by
      rw [layerRows_self]
      exact zero_mem_rowPolydiscC (by positivity))
    (by
      rw [layerRows_self, norm_zero, mul_zero]
      exact hc₂.le)
  refine ⟨hdefd, fun B' hB' ↦ ?_⟩
  rw [← hX.lieRows_boxLieField hL 𝔫 (hG := 𝔫.cubeTest.hG) hB']
  refine hA h𝔫.L_eq h𝔫.r_eq hL (h𝔫.eMc_eq ▸ h𝔫.eMc_le_eM₂) h𝔫.M₁_le hR hdiff
    (Label.isCriticalOn_boxBackgroundAt hback) hαc₁ (by rw [h𝔫.a₀v_eq]; linarith) hregF
    H'.two_mul_L_le H'.hasCollar (ℓ.componentSupport_subset X) H'.a₀v_nonneg (h𝔫.r_eq ▸ H'.a₀v_le)
      (by positivity)
    hdefd hu ?_ (fun i hi b hb hbX hbΛ ↦
      ⟨hX.mem_layerBonds_stageLocalSeq hL 𝔫 hb hbX hbΛ, hX.boxLieField_of_notMem hL (hi := hi)
        fun h ↦ hbΛ (Scales.bondsMeeting_mono sdiff_subset ((hX.mem_boxBonds hL).1 h).2.1)⟩)
    fun b _ ↦ hX.boxLieField_of_notMem hL (hi := Nat.zero_le _) fun h ↦
      absurd (hX.oldOrder_le_of_mem_boxBonds hL h) (Nat.not_le.2 hX.isActive.one_le_oldOrder)
  rw [SupportField.restrict_gauge, hF]
  rfl

end CoreLean.WilsonLoop
