module

public import CoreLean.WilsonLoop.Core.LastTestsExists
public import CoreLean.WilsonLoop.Core.LastTestsSmall
public import CoreLean.WilsonLoop.Core.StepTestsMeanDomain
public import CoreLean.WilsonLoop.Proof.BoxEntryTests
public import CoreLean.WilsonLoop.Proof.BoxPairNumbers
public import CoreLean.WilsonLoop.Proof.LastStageOldData
public import CoreLean.WilsonLoop.Proof.StageRoomStep

/-!
# The last stage has room at old data near `1` — `prop:last-tests`

The stages of the operation pass their room on, from the last one to the first
(`MinimiserConstants.IsStageRoomStepConstants`).  Here the last stage gets its room.  Let `X` be
small and old, let the test function `χ_n` of the label not vanish at `V` on the cubes of `X`, and
let the fields `F` of the layers below the order `n` be near `1` (`Label.IsOldDataNear`).  Then
there are data `W` which are `V` on the bonds of the order `n` off the box and `F` on the old bonds
which no stage writes, at which the data of the last stage are regular with the constant `3/2 a_⋆`
and its cascade function does not vanish.

The data `W` are the reference data `V_0` of the box of `V` on the other bonds of `𝐁_0`.  Then
the last stage is a case of the proof of `prop:last-tests`, with the gauge transformation `1`: the
field `B'` is the logarithm of `W V_0⁻¹`, and is not `0` on the old bonds of `𝐁_0` only.  Those have
a scale `i ≤ n₀`, where `V_0` is within a constant times `M⁷ L^{-N₀} ε_n` of `1`.  The test
`χ_{h,1/2}`, which the proposition assumes, does not vanish as the old data are near `1`.

## Main definitions

* `Label.IsSmallOld.lastStageRoomData`: the data `W`.
* `MinimiserConstants.IsLastStageRoomConstants`: below the bound `γ₀` of the couplings the last
  stage has room at old data near `1`.

## Main statements

* `AdmissibleConstants.exists_mul_startDepth_le`: `A M⁷ L^{-N₀} ε_n ≤ ε_i` at small couplings.
* `HasSupportMovedMinimiser.exists_lastStageFields_lastStageRoomData`: `U^♮_0` is a reference field
  for the data of the last stage of `W`.
* `MinimiserConstants.TwoMinimisersComparison.exists_hasStageRoomAt`: the room for given numbers of
  the lemmas.
* `MinimiserConstants.eventually_exists_isLastStageRoomConstants`: the numbers exist.

## Implementation notes

* **The old data.**  They enter the last stage on all the bonds of `𝐁_0` of the scales
  `h ≤ i ≤ n₀` which no stage writes, which lie in `W_i^{∼3} \ W_{i-1}^{∼8}` for `i > h`, and not
  in `W_h^{∼3}` only.  So `Label.IsOldDataNear` asks for the nearness within all of `X`.
* **The number `η`** of the nearness off the old region is `M⁷ L^{-N₀} ε_n`.  It is chosen before
  the fields.

## References

* Core, `prop:last-tests`, `lem:last-tests-conditions`, `prop:preparatory-tests`(i), (vi),
  `def:treated-components`, `def:box-fluctuation`, `eq:stage-factors`, `eq:a-star`.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The numbers -/

/-- **The start depth beats the cube size** (Core, `lem:last-tests-conditions`,
`def:treated-components`): for constants `a` of `def:admissible` with `p₀ ≥ 0`, the numbers `L`, `M`
and a constant `A ≥ 0` there is `γ₀ > 0` such that `A M⁷ L^{-N₀} ε_n ≤ ε_i`, `h ≤ i ≤ n`, for every
admissible system with `ĝ_k ≤ γ₀`, at every order at which some component can be small and old:
`L^{N₀-1} = R_{n₀+1}` is at least `(log ĝ_n⁻²)²`, and `ε_n ≤ (2N)^{1/2} ε_i`. -/
theorem AdmissibleConstants.exists_mul_startDepth_le (a : AdmissibleConstants) (ha : 0 ≤ a.p₀)
    {L : ℕ} (hL : 1 < L) (M : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, ∀ n ≤ S.k, P.IsActive S.toCubeSystem n →
        P.depth = S.depth a ĝ n → ∀ i, P.oldOrder n ≤ i → i ≤ n →
          A * ((S.M : ℝ) ^ 7 * ((S.L : ℝ) ^ P.startDepth S.toCubeSystem n)⁻¹ * S.ε n) ≤ S.ε i := by
  obtain ⟨γ₀, hγ₀, hN, hlog⟩ := (eventually_mem_nhdsWithin.and
    ((a.eventually_mul_depth_le_rpow hL 2 two_pos).and
      (a.eventually_forall_log_ref ((eventually_ge_atTop 1).and
        (eventually_ge_atTop (A * (M : ℝ) ^ 7)))))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ h hSL hSM hg P n hn hact hdepth i hi hin ↦ ?_⟩
  replace hN := hN h hg hSL n hn
  obtain ⟨hx, hxA⟩ := hlog h hg n hn
  rw [← hdepth] at hN
  subst hSL hSM
  set x := Real.log (ĝ n ^ (-2 : ℤ))
  have hx0 : 0 < x := one_pos.trans_le hx
  have hεn := S.ε_pos n hn
  have hεi := (S.ε_pos i (hin.trans hn)).le
  have hstart := hact.isStartDepth
  have hdep := hact.depth_lt
  have h₀ : √(2 * (P.depth : ℝ)) ≤ x := Real.sqrt_le_iff.2 ⟨hx0.le, by simpa using hN⟩
  have hdep1 : (1 : ℝ) ≤ P.depth := by exact_mod_cast P.one_le_depth
  -- `ε_n ≤ x ε_i`
  have h₁ : S.ε n ≤ x * S.ε i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₀ hεi)
    rcases hin.eq_or_lt with rfl | hlt
    · exact le_mul_of_one_le_left hεn.le (Real.one_le_sqrt.2 (by linarith))
    · refine (h.ε_le_sqrt_mul ha hlt hn hx0.le).trans ?_
      gcongr
      rw [OperationParams.oldOrder] at hi
      omega
  -- `x² ≤ L^{N₀}`
  have h₂ : x * x ≤ (S.L : ℝ) ^ P.startDepth S.toCubeSystem n := by
    have hi' : n - P.startDepth S.toCubeSystem n + 1 ≤ n := by
      have := hstart.1
      have := hstart.2.1
      omega
    have h₃ := h.log_rpow_le_R (hi'.trans hn)
    rw [← hstart.2.2, Nat.cast_pow] at h₃
    have hr0 : 0 < a.r := two_pos.trans_le a.two_le_r
    calc x * x = x ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
      _ ≤ x ^ a.r := Real.rpow_le_rpow_of_exponent_le hx a.two_le_r
      _ ≤ _ := (Real.rpow_le_rpow hx0.le (h.log_ref_anti hi' hn) hr0.le).trans h₃
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hL.le) (Nat.sub_le _ _)
  calc A * ((S.M : ℝ) ^ 7 * ((S.L : ℝ) ^ P.startDepth S.toCubeSystem n)⁻¹ * S.ε n)
      ≤ A * ((S.M : ℝ) ^ 7 * (x * x)⁻¹ * (x * S.ε i)) := by gcongr
    _ = A * (S.M : ℝ) ^ 7 / x * S.ε i := by field_simp
    _ ≤ 1 * S.ε i := mul_le_mul_of_nonneg_right ((div_le_one hx0).2 hxA) hεi
    _ = _ := one_mul _

/-- The error of the test `χ_{h,1/2}`. -/
private theorem test_comparison_le {Cc A q t a E ε : ℝ} (hCc : 0 ≤ Cc) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hE : 0 ≤ E) (hA : 80 * Cc ≤ A) (hta : t ≤ a) (h₁ : A * q ≤ ε) (h₂ : A * a * E ≤ ε) :
    10 * Cc * (2 * q + E * (2 * t)) ≤ ε / 2 := by
  have e₁ : 80 * Cc * q ≤ A * q := mul_le_mul_of_nonneg_right hA hq
  have hA₀ : 0 ≤ A := (by positivity : 0 ≤ 80 * Cc).trans hA
  have e₂ : 80 * Cc * t * E ≤ A * a * E := by gcongr
  linarith

/-- **The errors of the two comparisons of the last stage** (Core, the proof of `prop:last-tests`,
`eq:last-tests-near`, `eq:last-tests-away`) where the deviation `ϖ` is at most a multiple `C' q` of
a number `q` with `A q ≤ ε`, for the exponential `E`. -/
private theorem mul_comparison_le {Cc Cs B₃ C' aStar A q ϖ E ε : ℝ} (hCc : 0 ≤ Cc) (hCs : 0 ≤ Cs)
    (hB₃ : 0 ≤ B₃) (hC' : 0 ≤ C') (ha : 0 ≤ aStar) (hq : 0 ≤ q) (hϖ₀ : 0 ≤ ϖ) (hE₀ : 0 ≤ E)
    (hE₁ : E ≤ 1) (hA : 1920 * (Cc * C') + 1280 * (Cc * Cs * B₃) ≤ A) (hϖ : ϖ ≤ C' * q)
    (h₁ : A * q ≤ ε) (h₂ : A * aStar * E ≤ ε) :
    10 * Cc * (2 * ϖ + E * (2 * (Cs * (B₃ * (2 * aStar)) + 2 * ϖ))) ≤ 1 / 16 * ε := by
  have hX : 0 ≤ Cc * C' := by positivity
  have hY : 0 ≤ Cc * Cs * B₃ := by positivity
  have h₃ : 1920 * (Cc * C') * q ≤ ε := (mul_le_mul_of_nonneg_right (by linarith) hq).trans h₁
  have h₄ : 1280 * (Cc * Cs * B₃) * aStar * E ≤ ε := by
    refine le_trans ?_ h₂
    gcongr
    linarith
  have h₅ : Cc * ϖ ≤ Cc * C' * q := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hϖ hCc
  have h₆ : Cc * ϖ * E ≤ Cc * ϖ := mul_le_of_le_one_right (by positivity) hE₁
  calc _ = 20 * (Cc * ϖ) + 40 * (Cc * Cs * B₃ * aStar * E) + 40 * (Cc * ϖ * E) := by ring
    _ ≤ _ := by linarith

/-! ### The data -/

section Data

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (V₀ F : Data G C.toScales) (V : GField G (C.cellNum n))

open Classical in
/-- **The data at which the last stage has room** (Core, `def:box-fluctuation`(i),
`def:label-data`): the reference data `V₀` on the bonds of `𝐁_0` of the order `n` and on those which
a stage writes, and elsewhere `V` at the order `n` and `F` at the other orders. -/
def Label.IsSmallOld.lastStageRoomData : Data G C.toScales :=
  Data.piecewise (fun i hi ↦ {b ∈ hX.boxBonds hL i hi | i = n ∨
    .inl ⟨i, b⟩ ∈ ℓ.stageChainIndex P.toOperationParams X n}) V₀ (Function.update F n V)

variable {hX hL V₀ F V}

theorem Label.IsSmallOld.lastStageRoomData_apply_of_mem {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.boxBonds hL i hi)
    (h : i = n ∨ .inl ⟨i, b⟩ ∈ ℓ.stageChainIndex P.toOperationParams X n) :
    hX.lastStageRoomData hL V₀ F V i b.1 b.2 = V₀ i b.1 b.2 := by
  classical
  exact Data.piecewise_apply_of_mem hi (mem_filter.2 ⟨hb, h⟩)

/-- At the order `n` and off `𝐁_0` the data are `V`. -/
theorem Label.IsSmallOld.lastStageRoomData_apply_self {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ hX.boxBonds hL n ℓ.ord_le) :
    hX.lastStageRoomData hL V₀ F V n b.1 b.2 = V b.1 b.2 := by
  classical
  refine (Data.piecewise_apply_of_notMem ℓ.ord_le fun h ↦ hb (mem_filter.1 h).1).trans ?_
  rw [Function.update_self]

/-- Below the order `n` the data are `F` on the bonds which are not both of `𝐁_0` and written by a
stage. -/
theorem Label.IsSmallOld.lastStageRoomData_apply_of_lt {i : ℕ} (hi : i ≤ C.k) (hin : i < n)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.boxBonds hL i hi →
      .inl ⟨i, b⟩ ∉ ℓ.stageChainIndex P.toOperationParams X n) :
    hX.lastStageRoomData hL V₀ F V i b.1 b.2 = F i b.1 b.2 := by
  classical
  refine (Data.piecewise_apply_of_notMem hi fun h ↦ ?_).trans ?_
  · obtain ⟨h₁, h₂⟩ := mem_filter.1 h
    exact hb h₁ (h₂.resolve_left hin.ne)
  · rw [Function.update_of_ne hin.ne]

/-- **The data deviate from the reference data on the old bonds of `𝐁_0` only** (Core,
`def:box-fluctuation`(i)): let `F` be near `1`, within `q` off the old region, and `V₀` within `t`
of `1` on the bonds of `𝐁_0` of a scale `i ≤ n₀`.  Then on `𝐁_0` the data are within `q + t` of
`V₀`. -/
theorem Label.IsSmallOld.bondDeviation_lastStageRoomData_le {θ : ℝ≥0∞} {q t : ℝ} (hq : 0 ≤ q)
    (ht : 0 ≤ t) (hF : ℓ.IsOldDataNear P X θ (ENNReal.ofReal q) F)
    (hV₀ : ∀ i (hi : i ≤ C.k), i < n → i ≤ P.baseOrder C n → ∀ b ∈ hX.boxBonds hL i hi,
      ‖((V₀ i b.1 b.2 : GLN) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ t)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.boxBonds hL i hi) :
    bondDeviation (hX.lastStageRoomData hL V₀ F V i) (V₀ i) b ≤ ENNReal.ofReal (q + t) := by
  by_cases h : i = n ∨ .inl ⟨i, b⟩ ∈ ℓ.stageChainIndex P.toOperationParams X n
  · rw [bondDeviation_congr (V' := V₀ i) (lastStageRoomData_apply_of_mem hi hb h) rfl,
      bondDeviation_self]
    exact zero_le
  obtain ⟨hne, hc⟩ := not_or.1 h
  have hin : i < n := lt_of_le_of_ne (hX.mem_boxBonds_cases hL hb).2.1 hne
  have hl := hX.mem_layerBonds_of_notMem_stageChainIndex hL hin hb hc
  have h₀ := hX.le_baseOrder_of_mem_bondsMeeting_Ω hL hin hb (by
    rw [DomainSeq.layerBonds_eq_sdiff] at hl
    exact (mem_sdiff.1 hl).1)
  have h₁ := (hF i hi hin b (hX.mem_bondsWithin_of_mem_boxBonds hL hb) hl).2
    (hX.disjoint_bondCells_Z_of_notMem_stageChainIndex hL hin hb hc)
  rw [bondDeviation_congr (V' := F i) (lastStageRoomData_apply_of_lt hi hin fun _ ↦ hc) rfl,
    ENNReal.ofReal_add hq ht]
  refine (bondDeviation_le_add _ 1 _ _).trans (add_le_add h₁ ?_)
  rw [bondDeviation_comm]
  exact (bondDeviation_le_ofReal_iff_norm_sub_le (W := 1) ht).2 (hV₀ i hi hin h₀ b hb)

end Data

/-! ### The room for given numbers of the lemmas -/

section Main

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ}
  {Q : LocalisedBackgroundConstants} {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **`U^♮_0` is a reference field for the data at which the last stage has room** (Core, the proof
of `prop:last-tests`, "The reference field").  There are `c > 0` and `C₁ ≥ 1`, which depend on none
of `M`, the lattice, the label and the fields, with the following property.  Let `X` be small and
old, let the plaquettes of `V` in `X` be at most `5/2 ε`, with `ε` small as in
`eq:box-general-smallness` for `c`, and let `F` be near `1`, within `q = M⁷ L^{-N₀} ε` off the old
region.  Then `U^♮_0` at `V` has the properties `LastStageFields` for the data of the last stage of
`W = lastStageRoomData`, with `δ = C₁ q` and some `ϑ ≤ C₁ q`, and these data are `W` on the bonds
with an end in `W_h^{∼1}`. -/
theorem HasSupportMovedMinimiser.exists_lastStageFields_lastStageRoomData (hL28 : 28 ≤ L)
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ c C₁ : ℝ, 0 < c ∧ 1 ≤ C₁ ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
        𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X) (ε q : ℝ), 0 < ε →
        q = (C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.startDepth C n)⁻¹ * ε →
        (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
      ∀ V : GField G (C.cellNum n),
        C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (5 / 2 * ε) V →
      ∀ (θ : ℝ≥0∞) (F : Data G C.toScales), ℓ.IsOldDataNear P X θ (ENNReal.ofReal q) F →
      ∀ W : Data G C.toScales, W = hX.lastStageRoomData hL
          (ℓ.boxReferenceData P X 𝔫 1 (c₉ * (C.M : ℝ)⁻¹ ^ 10) V) F V →
      (∃ ϑ ≤ C₁ * q, ∃ B', hX.LastStageFields hL 𝔫 (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * (5 / 2 * ε))
        (C₁ * q) ϑ B' (hX.stageLocalData hL 𝔫 P.depth W)
          (ℓ.boxReferenceField P X 𝔫 1 (c₉ * (C.M : ℝ)⁻¹ ^ 10) V)) ∧
        ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
          b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) →
            hX.stageLocalData hL 𝔫 P.depth W i b.1 b.2 = W i b.1 b.2 := by
  obtain ⟨c₁, C₀, hc₁, -, hC₀, H₁⟩ := hS.exists_lastStageFields hL28 hK hMc hc hb
  obtain ⟨c₂, C₂, hc₂, hC₂, H₂⟩ :=
    hS.exists_norm_boxReferenceData_sub_one_le hL28 hK hMc hc hb
  have hr₀ := hr.pos
  set C₁ := 2 + 5 * C₂ + 5 / 2 * C₀ with hC₁
  have hC₁₀ : 0 < C₁ := by positivity
  refine ⟨min (min c₁ (c₂ / 3)) (min 1 r / C₁), C₁, by positivity, by linarith, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε q hε hq h16 h5 V hV θ F hF W hW
  set V₀ := ℓ.boxReferenceData P X 𝔫 1 (c₉ * (C.M : ℝ)⁻¹ ^ 10) V with hV₀
  have hle₁ : min (min c₁ (c₂ / 3)) (min 1 r / C₁) ≤ c₁ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : min (min c₁ (c₂ / 3)) (min 1 r / C₁) ≤ c₂ / 3 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hL1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hq₀ : 0 ≤ q := hq ▸ by positivity
  have hqM : q ≤ (C.M : ℝ) ^ 16 * ε := by
    rw [hq]
    refine mul_le_mul_of_nonneg_right ?_ hε.le
    exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))).trans
      (pow_le_pow_right₀ hM (by norm_num))
  have hqC : C₁ * q ≤ min 1 r := by
    have := (hqM.trans h16).trans (min_le_right _ _)
    rwa [le_div_iff₀' hC₁₀] at this
  -- the reference data on the old bonds of the box
  have hact := hX.isActive
  have hstart := hact.isStartDepth
  have href : ∀ i (hi : i ≤ C.k), i < n → i ≤ P.baseOrder C n → ∀ b ∈ hX.boxBonds hL i hi,
      ‖((V₀ i b.1 b.2 : GLN) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 5 / 2 * C₂ * q := by
    intro i hi hin hi₀ b hbB
    have hsp : C.spacing i / C.spacing n ≤ ((C.L : ℝ) ^ P.startDepth C n)⁻¹ := by
      rw [C.spacing_div_spacing_eq_inv_pow hin.le]
      have h₁ := hact.depth_lt
      have h₂ := hstart.2.1
      refine inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 ?_)
      rw [OperationParams.baseOrder] at hi₀
      omega
    refine (H₂ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX (5 / 2 * ε) (by positivity) (by linarith) (by linarith) V hV
      1 i hi hin b hbB).trans ?_
    calc _ ≤ C₂ * ((C.M : ℝ) ^ 7 * (5 / 2 * ε) * ((C.L : ℝ) ^ P.startDepth C n)⁻¹) := by gcongr
      _ = _ := by rw [hq]; ring
  have hdev : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
      bondDeviation (W i) (V₀ i) b ≤ ENNReal.ofReal (C₁ * q / 2) := fun i hi b hbB ↦ by
    rw [hW]
    refine (Label.IsSmallOld.bondDeviation_lastStageRoomData_le hq₀ (by positivity) hF href hi
      hbB).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hC₁]
    linarith only [mul_nonneg hC₀ hq₀]
  have hlt : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, bondDeviation (W i) (V₀ i) b < 1 :=
    fun i hi b hbB ↦ (hdev i hi b hbB).trans_lt (ENNReal.ofReal_lt_one.2
      (by linarith [hqC.trans (min_le_left _ _)]))
  -- the data of the last stage
  have hD {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi) :=
    hX.stageLocalData_eq_of_forall_boxBonds hL (V₀ := V₀) (W := W)
      (B' := fun i b ↦ bondLog (W i) (V₀ i) b) (V := V) (fun b hb ↦ by
        rw [hW]
        refine (Label.IsSmallOld.lastStageRoomData_apply_self fun h ↦ (mem_sdiff.1 hb).2 ?_).symm
        exact Scales.bondsMeeting_mono sdiff_subset ((hX.mem_boxBonds hL).1 h).2.1)
      (fun i hi b hbB ↦ by
        have e : expU (Complex.I • bondLog (W i) (V₀ i) b) =
            ((W i b.1 b.2 * (V₀ i b.1 b.2)⁻¹ : G.carrier) : GLN) := Units.ext (by
          rw [expU_val]
          exact exp_I_smul_bondLog (hlt i hi b hbB))
        rw [e, ← Subgroup.coe_mul, inv_mul_cancel_right]) hi hb
  have hF' := (H₁ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX (5 / 2 * ε) (by positivity) (by linarith) (by linarith) V
    hV 1).2 (fun i b ↦ bondLog (W i) (V₀ i) b) (δ := C₁ * q) (by positivity)
    (fun i hi b hbB ↦ ⟨bondLog_mem_lie hr ((hdev i hi b hbB).trans (ENNReal.ofReal_le_ofReal
        (by linarith [hqC.trans (min_le_right _ _), mul_nonneg hC₁₀.le hq₀]))),
      norm_bondLog_le_of_bondDeviation_le (by positivity) (hqC.trans (min_le_left _ _))
        (hdev i hi b hbB)⟩)
    (hX.stageLocalData hL 𝔫 P.depth W) (fun i hi b hb ↦ (hD hi hb).1) fun i hi b hb ↦ (hD hi hb).2.1
  refine ⟨⟨_, ?_, _, hF'⟩, fun i hi b hb ↦ (hD hi hb).2.2⟩
  have hLN : ((C.L : ℝ) ^ P.depth)⁻¹ ≤ ((C.L : ℝ) ^ P.startDepth C n)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 hstart.2.1.le)
  calc _ ≤ C₀ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.startDepth C n)⁻¹ * (5 / 2 * ε)) := by gcongr
    _ = 5 / 2 * C₀ * q := by rw [hq]; ring
    _ ≤ C₁ * q := mul_le_mul_of_nonneg_right (by linarith) hq₀

/-- **The last stage has room at a reference field** (Core, the proof of `prop:last-tests`): where
the data of the last stage of `W` have a reference field and the test `χ_{h,1/2}` does not vanish,
and the errors of the two comparisons of the proof are small. -/
theorem Label.IsSmallOld.LastStageReference.hasStageRoomAt {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {Cs cs α α' α'' a a' a₁ δ ϑ ϖ b ρ : ℝ} {ε : ℕ → ℝ}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {V W : Data G C.toScales}
    {U₀ : GField G C.size}
    (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' (hX.stageLocalData hL 𝔫 P.depth W) U₀)
    (h' : hX.LastStageNear hL 𝔫 a a' ϖ V (hX.stageLocalData hL 𝔫 P.depth W))
    (hreg : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
      (hX.stageLocalData hL 𝔫 P.depth W) a₁)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hK : K.TwoMinimisersComparison hr hG eMc Kd Q) (hs : IsAxialStraightConstants hr hG Cs cs)
    (ha' : a' ≤ K.a₁v) (hsm : K.IsLastStageSmall Kd Q eMc Cs cs α' α a δ ϑ)
    (hsm' : K.IsLastStageSmall Kd Q eMc Cs cs α'' (K.B₃ * a') a (2 * ϖ) 0)
    (hκ₀ : 0 < 𝔫.κs) (hκ : 𝔫.κs ≤ 1 / 4) (hroom : LastStageRoom C P n ε b ρ)
    (hε₀ : 0 < ε (P.oldOrder n)) (hε : ∀ i ≤ n, 𝔫.ε i = ENNReal.ofReal (ε i))
    (htest : softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 V / 𝔫.ε (P.oldOrder n)) ≠ 0)
    (hnear : 10 * Q.Cc * (2 * ϖ + Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))) *
      (2 * (Cs * (K.B₃ * a) + 2 * ϖ))) ≤ ε (P.oldOrder n) / 8)
    (haway : ∀ j, P.oldOrder n ≤ j → j ≤ n →
      10 * Q.Cc * (δ + Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))) *
        (2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ))) ≤ 1 / 16 * ε j)
    (hU₀ : ∀ p ∈ plaquettesIn (ℓ.componentInterior X), (plaqDev U₀ p : ℝ) ≤
      (5 / 2 + b * Real.exp (-(ρ * ((plaqInfDinf p
        (ℓ.treatedBox P.toOperationParams X)).toNat / (C.L : ℝ) ^ n)))) * ε n *
          (C.spacing 0 / C.spacing n) ^ 2) :
    hX.HasStageRoomAt hL 𝔫 P.depth a₁ W := by
  have hpl := h.lastStagePlaquettes (F := (hX.stageMinimiser hL 𝔫 P.depth W).extend 1) h' hS h𝔱 hK
    hs ha' hsm hsm' (SupportField.restrict_extend _ _) hκ₀ hκ hε₀ (hε _ (P.oldOrder_le n)) htest
    hnear haway hU₀
  have hregv : hX.IsStageRegular hL 𝔫 P.depth W :=
    h.isRegularData.mono (hsm.a_le.trans hS.a₁v_eq.ge)
  exact ⟨hreg, (hpl.cascadeFunction_eq_one hroom (fun i _ hi ↦ hε i hi) hκ₀ hregv).trans_ne
    one_ne_zero⟩

/-- **The last stage has room at a reference field and old data near `1`** (Core, the proof of
`prop:last-tests`): the numbers of `LastStageReference.hasStageRoomAt` where the data `D_h` are
within `θ` of `1` and within `q` off the old region, the data of the last stage are regular with
`3/2 a_⋆`, and the reference field has `δ + ϑ ≤ C' q`.  The smallness is `A q ≤ ε_i` and
`A a_⋆ e^{-δ₂ M R_h / 8} ≤ ε_i` for the scales `h ≤ i ≤ n`. -/
theorem Label.IsSmallOld.LastStageFields.hasStageRoomAt {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {Cs cs α δ ϑ b ρ A C' q θ : ℝ} {ε : ℕ → ℝ}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {W : Data G C.toScales}
    {U₀ : GField G C.size}
    (h : hX.LastStageFields hL 𝔫 α δ ϑ B' (hX.stageLocalData hL 𝔫 P.depth W) U₀)
    (hreg : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
      (hX.stageLocalData hL 𝔫 P.depth W) (3 / 2 * P.aStar))
    (hD : IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
      (ℓ.boxHalfData P X W) P.aStar)
    (hW : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) →
        hX.stageLocalData hL 𝔫 P.depth W i b.1 b.2 = W i b.1 b.2)
    (hdev : ∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.boxHalfSites P X) →
      bondDeviation (ℓ.boxHalfData P X W i) 1 b ≤ ENNReal.ofReal θ ∧
        (Disjoint (C.bondCells hi b) (ℓ.Z (P.oldOrder n)) →
          bondDeviation (ℓ.boxHalfData P X W i) 1 b ≤ ENNReal.ofReal q))
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hK : K.TwoMinimisersComparison hr hG eMc Kd Q) (hs : IsAxialStraightConstants hr hG Cs cs)
    (hsm : K.IsLastStageSmall Kd Q eMc Cs cs (2 * K.B₃ * P.aStar) α (2 * P.aStar) δ ϑ)
    (hsm' : K.IsLastStageSmall Kd Q eMc Cs cs (2 * K.B₃ * P.aStar) (K.B₃ * P.aStar) (2 * P.aStar)
      (2 * (δ + ϑ)) 0)
    (hκ₀ : 0 < 𝔫.κs) (hκ : 𝔫.κs ≤ 1 / 4) (hroom : LastStageRoom C P n ε b ρ)
    (hε₀ : 0 < ε (P.oldOrder n)) (hε : ∀ i ≤ n, 𝔫.ε i = ENNReal.ofReal (ε i))
    (hq : 0 ≤ q) (hqθ : q ≤ θ) (hθr : θ ≤ r) (hθa : θ ≤ P.aStar)
    (hsum : 2 * q + 2 * θ ≤ 8 * Q.Cs * K.B₃ * Q.aCirc) (hC' : 0 ≤ C') (hδϑ : δ + ϑ ≤ C' * q)
    (hA₁ : 80 * Q.Cc ≤ A) (hA₂ : 1920 * (Q.Cc * C') + 1280 * (Q.Cc * Cs * K.B₃) ≤ A)
    (hqε : ∀ i, P.oldOrder n ≤ i → i ≤ n → A * q ≤ ε i)
    (hexp : ∀ i, P.oldOrder n ≤ i → i ≤ n →
      A * P.aStar * Real.exp (-(Q.δ₂ / 8 * (C.M * C.R (P.oldOrder n)))) ≤ ε i)
    (hU₀ : ∀ p ∈ plaquettesIn (ℓ.componentInterior X), (plaqDev U₀ p : ℝ) ≤
      (5 / 2 + b * Real.exp (-(ρ * ((plaqInfDinf p
        (ℓ.treatedBox P.toOperationParams X)).toNat / (C.L : ℝ) ^ n)))) * ε n *
          (C.spacing 0 / C.spacing n) ^ 2) :
    hX.HasStageRoomAt hL 𝔫 P.depth (3 / 2 * P.aStar) W := by
  have hold := P.oldOrder_le n
  have ha := P.aStar_pos
  have hCc := Q.Cc_nonneg
  have hδ₂ := Q.δ₂_pos
  have hB₃ := K.B₃_pos
  have hCs : 0 ≤ Cs := zero_le_one.trans hs.one_le
  have hA₀ : 0 ≤ A := (by positivity : 0 ≤ 80 * Q.Cc).trans hA₁
  have href : hX.LastStageReference hL 𝔫 α (2 * P.aStar) δ ϑ B' _ U₀ :=
    { h with
      a_nonneg := by positivity
      isRegularData := hreg.mono (by linarith) }
  have hnear := href.lastStageNear ha.le hD hW
  have hE : Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))) ≤
      Real.exp (-(Q.δ₂ / 8 * (C.M * C.R (P.oldOrder n)))) := by
    gcongr
    linarith
  have hcomp (i : ℕ) (hi : P.oldOrder n ≤ i) (hin : i ≤ n) :
      10 * Q.Cc * (2 * (δ + ϑ) + Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))) *
        (2 * (Cs * (K.B₃ * (2 * P.aStar)) + 2 * (δ + ϑ)))) ≤ 1 / 16 * ε i :=
    mul_comparison_le hCc hCs hB₃.le hC' ha.le hq (add_nonneg h.δ_nonneg h.ϑ_nonneg)
      (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) hA₂ hδϑ
      (hqε i hi hin)
      ((mul_le_mul_of_nonneg_left hE (by positivity)).trans (hexp i hi hin))
  have hahalf : P.aStar ≤ K.a₁v := by linarith [hsm.a_le]
  have htest := hnear.softChi_boxHalfTest_ne_zero hS hK hsm.isOperationClass hahalf
    (by linarith [mul_pos hB₃ ha]) le_rfl hq hqθ hθr hsum hdev hκ₀ (hε _ hold)
    (test_comparison_le hCc hq (hq.trans hqθ) (Real.exp_pos _).le hA₁ hθa (hqε _ le_rfl hold)
      (hexp _ le_rfl hold))
  refine href.hasStageRoomAt hnear hreg hS h𝔱 hK hs hahalf hsm hsm' hκ₀ hκ hroom hε₀ hε htest
    ((hcomp _ le_rfl hold).trans (by linarith)) (fun j hj hjn ↦ le_trans ?_ (hcomp j hj hjn)) hU₀
  have hδ := h.δ_nonneg
  have hϑ := h.ϑ_nonneg
  exact mul_le_mul_of_nonneg_left (add_le_add (by linarith) (mul_le_mul_of_nonneg_left
    (by linarith) (Real.exp_pos _).le)) (by positivity)

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The data `D_h` of the data at which the last stage has room** (Core,
`def:box-fluctuation`(v)): on the bonds of the layers of the sequence of the box in
`W_h^{∼3} ∩ W⁺` they are within `θ` of `1`, and within `η` where the blocks of the bond do not meet
`Z_h`, if the old data `F` are. -/
theorem Label.IsSmallOld.bondDeviation_boxHalfData_lastStageRoomData_le {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}
    {θ η : ℝ≥0∞} {F V₀ : Data G C.toScales} {V : GField G (C.cellNum n)}
    (hF : ℓ.IsOldDataNear P X θ η F) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi)
    (hbH : b ∈ C.bondsWithin i hi (ℓ.boxHalfSites P X)) :
    bondDeviation (ℓ.boxHalfData P X (hX.lastStageRoomData hL V₀ F V) i) 1 b ≤ θ ∧
      (Disjoint (C.bondCells hi b) (ℓ.Z (P.oldOrder n)) →
        bondDeviation (ℓ.boxHalfData P X (hX.lastStageRoomData hL V₀ F V) i) 1 b ≤ η) :=
  hX.bondDeviation_boxHalfData_le hL hF (fun _ hi hin _ _ hbW ↦
    lastStageRoomData_apply_of_lt hi hin fun h ↦ absurd hbW ((hX.mem_boxBonds hL).1 h).2.2) hb hbH

/-- **The data of the last stage are regular at a reference field and old data near `1`** (Core, the
proof of `prop:last-tests`, `prop:regular-data`): there are `c > 0` and `A ≥ 1`, which depend on
`G`, `r_G` and `L` only, such that for `D_h` within `θ ≤ c` of `1` the data `D_h` are regular with
`A θ`, and the data of the last stage with `max (A (α + δ)) (A θ + 4 (δ + ϑ))`. -/
theorem Label.IsSmallOld.LastStageFields.exists_isRegularData_of_bondDeviation_le
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {α δ ϑ θ : ℝ}
      {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {W : Data G C.toScales}
      {U₀ : GField G C.size},
      hX.LastStageFields hL 𝔫 α δ ϑ B' (hX.stageLocalData hL 𝔫 P.depth W) U₀ →
      α ≤ c → δ ≤ c → 0 ≤ θ → θ ≤ c →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
        b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) →
          hX.stageLocalData hL 𝔫 P.depth W i b.1 b.2 = W i b.1 b.2) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.boxHalfSites P X) →
          bondDeviation (ℓ.boxHalfData P X W i) 1 b ≤ ENNReal.ofReal θ) →
      IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) (ℓ.boxHalfData P X W)
          (A * θ) ∧
        IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
          (hX.stageLocalData hL 𝔫 P.depth W) (max (A * (α + δ)) (A * θ + 4 * (δ + ϑ))) := by
  obtain ⟨c₂, A₂, hc₂, hA₂, h₂⟩ := Label.IsSmallOld.LastStageFields.exists_isRegularData hr hG L
  obtain ⟨c₃, A₃, hc₃, hA₃, h₃⟩ := Label.IsSmallOld.exists_isRegularData_boxHalfData hr hG L
  refine ⟨min c₂ c₃, max A₂ A₃, lt_min hc₂ hc₃, hA₂.trans (le_max_left _ _), ?_⟩
  intro K eMc C 𝔫 hS n ℓ P X hX hL α δ ϑ θ B' W U₀ h hα hδ hθ₀ hθ hW hdev
  have hD := (h₃ hS hX hθ₀ (hθ.trans (min_le_right _ _)) fun i hi b hb hb₁ hb₂ ↦
    hdev i hi b hb (Scales.mem_bondsWithin.2 ⟨hb₁, hb₂⟩)).mono
      (mul_le_mul_of_nonneg_right (le_max_right A₂ A₃) hθ₀)
  refine ⟨hD, (h₂ hS h (hα.trans (min_le_left _ _)) (hδ.trans (min_le_left _ _)) hD hW).mono ?_⟩
  exact max_le_max (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (add_nonneg h.α_nonneg h.δ_nonneg)) le_rfl

/-- **`eq:box-background-plaquettes` for `U^♮_0` at small numbers of the system** (Core,
`prop:box-background`(ii), the proof of `prop:last-tests`): the bound of the plaquettes of the
reference field in `X^{∼-1}`, as `LastStageReference.lastStagePlaquettes` reads it. -/
theorem Label.IsBoxTested.plaqDev_boxReferenceField_le {S : ParameterSystem}
    {𝔫 : StageNumbers S.toCubeSystem G} {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
    {X : Finset (S.pi n ℓ.ord_le).Idx} {V : GField G (S.cellNum n)} (h : ℓ.IsBoxTested P X 𝔫 V)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) {C₁₄ c A δ : ℝ}
    (hb : K.IsBoxPlaquetteConstants hr hG Q eMc P.aStar c₉ c₁₀ C₁₄) (hnum : 𝔫.HasSystemNumbers n)
    (hκ : S.κs ≤ 1 / 4) (hsm : S.IsLastTestsSmall P A δ c n) (hc : c ≤ c₁₀) (hδ : δ ≤ Q.δ₂)
    (hA : 10 * Q.Cc * Q.Cs ≤ A) (R : SignedPerm (Fin 4)) {p : Site S.size × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn (ℓ.componentInterior X)) :
    (plaqDev (ℓ.boxReferenceField P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V) p : ℝ) ≤
      (5 / 2 + C₁₄ * (S.M : ℝ) ^ 6 * Real.exp (-(Q.δ₂ / 2 * ((plaqInfDinf p
        (ℓ.treatedBox P.toOperationParams X)).toNat / (S.L : ℝ) ^ n)))) * S.ε n *
          (S.spacing 0 / S.spacing n) ^ 2 := by
  have hε := S.ε_pos n ℓ.ord_le
  have hκ' : 𝔫.κs ≤ 1 / 4 := hnum.κs_eq ▸ hκ
  have ha := P.aStar_pos
  have hCc := Q.Cc_nonneg
  have hCs := Q.Cs_pos
  have hpX : p ∈ plaquettesIn ((S.pi n ℓ.ord_le).unionSites X) :=
    mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 hp).1,
      (mem_plaquettesIn.1 hp).2.trans (CubeGrid.shrinkSites_subset _ _)⟩
  rw [Label.plaqDev_boxReferenceField (SupportField.restrict_extend 1 _) hpX]
  refine (h.plaqDev_boxMinimiserAt_le hX hS h𝔱 hb (hnum.κs_eq ▸ S.κs_pos) hκ'
    hsm.isBoxSmall.seven_le_R hε (hnum.ε_eq n le_rfl)
    (hsm.isBoxSmall.pow_sixteen_mul_ε_le.trans hc) (hsm.isBoxSmall.pow_five_mul_R_mul_ε_le.trans hc)
    (le_trans ?_ hsm.exp_R_le) R (SupportField.restrict_extend _ _) hpX
      (mem_plaquettesIn.1 hp).2).trans ?_
  · have hA₀ : 0 ≤ A := (by positivity : 0 ≤ 10 * Q.Cc * Q.Cs).trans hA
    gcongr
  · gcongr
    linarith

/-- **The last stage has room at old data near `1`, for given numbers of the lemmas** (Core, the
proof of `prop:last-tests`; `def:treated-components`).  Let `K` be numbers of `thm:minimiser`, `Kd'`
numbers of `lem:support-moved-minimiser`, and let `lem:two-minimisers`(ii) hold with the numbers
`Kd` and `Q` for the block size `M_c = L^{eMc} ≥ L R₂ M₁`.  There is a bound `a₀ > 0` of `a_⋆`, and
for numbers of `prop:free-data` and `prop:box-general` a constant `A ≥ 1`, and for every `a_⋆ ≤ a₀`
a number `c > 0` with the following property.  Let `X` be small and old and the numbers of the
system be small (`IsLastTestsSmall`, and `A q ≤ ε_i`, `h ≤ i ≤ n`, for `q = M⁷ L^{-N₀} ε_n`), let
the tests of the box (`IsBoxTested`) and the test function `χ_n` of the cubes of `X` not vanish at
`V`, and let `F` be within `θ ≤ c` of `1`, and within `q` off the old region.  Then there are data
`W` which are `V` on the bonds of the order `n` off the box and `F` on the old bonds which no stage
writes, at which the last stage has room with the constant `3/2 a_⋆`. -/
theorem MinimiserConstants.TwoMinimisersComparison.exists_hasStageRoomAt (hL28 : 28 ≤ L)
    (htwo : K.TwoMinimisersComparison hr hG eMc Kd Q) (hK : K.IsMinimalOrbit hr hG)
    (hS : HasSupportMovedMinimiser K hr hG Kd') (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hf : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ a₀ > (0 : ℝ), ∃ A ≥ (1 : ℝ), ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → ∃ c > (0 : ℝ),
      ∀ (S : ParameterSystem) (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G),
        𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams)
        (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X),
        𝔫.HasSystemNumbers n → S.κs ≤ 1 / 4 → P.aStar = aStar →
        S.IsLastTestsSmall P A (Q.δ₂ / 8) c n →
      ∀ q : ℝ, q = (S.M : ℝ) ^ 7 * ((S.L : ℝ) ^ P.startDepth S.toCubeSystem n)⁻¹ * S.ε n →
        (∀ i, P.oldOrder n ≤ i → i ≤ n → A * q ≤ S.ε i) →
      ∀ V : GField G (S.cellNum n), ℓ.IsBoxTested P X 𝔫 V →
        𝔫.toHistoryTests.regionTest n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) V ≠ 0 →
      ∀ (θ : ℝ) (F : Data G S.toScales), θ ≤ c →
        ℓ.IsOldDataNear P X (ENNReal.ofReal θ) (ENNReal.ofReal q) F →
      ∃ W : Data G S.toScales,
        (∀ b ∈ ℓ.offBoxBonds P X, W n b.1 b.2 = V b.1 b.2) ∧
        (∀ i (_ : i ≤ S.k), ∀ b : Fin 4 × Site (S.cellNum i),
          (⟨i, b⟩ : S.toScales.Bond) ∈ ℓ.dataBonds X →
          .inl ⟨i, b⟩ ∉ ℓ.stageChainIndex P.toOperationParams X n → i < n →
            W i b.1 b.2 = F i b.1 b.2) ∧
        hX.HasStageRoomAt hL 𝔫 P.depth (3 / 2 * P.aStar) W := by
  obtain ⟨Cs, cs, hs⟩ := exists_isAxialStraightConstants (G := G) hr hG
  obtain ⟨a₀, s, ha₀, hs₀, hsmall⟩ := K.exists_forall_isLastStageSmall hs Kd Q eMc
  obtain ⟨c₁, C₁, hc₁, hC₁, hstage⟩ :=
    hS.exists_lastStageFields_lastStageRoomData hL28 hK hMc hf hb
  obtain ⟨c₂, A₂, hc₂, hA₂, hreg₂⟩ :=
    Label.IsSmallOld.LastStageFields.exists_isRegularData_of_bondDeviation_le hr hG L
  obtain ⟨C, -, hplaq⟩ := htwo.exists_isBoxPlaquetteConstants hL28 hK
    ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))).trans hMc) hf hb
  have hr₀ := hr.pos
  have hB₃ := K.B₃_pos
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hf.one_le
  have hCs : 0 ≤ Cs := zero_le_one.trans hs.one_le
  have hCc := Q.Cc_nonneg
  have hQs := Q.Cs_pos
  have hQa := Q.aCirc_pos
  have hδ₂ := Q.δ₂_pos
  have hC₁₀ : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hA₂₀ : 0 < A₂ := zero_lt_one.trans_le hA₂
  -- the constant `A`
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hX₀ : 0 ≤ Q.Cc * (2 * C₁) := by positivity
  have hY₀ : 0 ≤ Q.Cc * Cs * K.B₃ := by positivity
  have hZ₀ : 0 ≤ 10 * Q.Cc * Q.Cs := by positivity
  refine ⟨a₀, ha₀, 12 + 16 * max C 0 + 10 * Q.Cc * Q.Cs + 80 * Q.Cc +
    (1920 * (Q.Cc * (2 * C₁)) + 1280 * (Q.Cc * Cs * K.B₃)), by linarith, fun a ha haa ↦ ?_⟩
  set A := 12 + 16 * max C 0 + 10 * Q.Cc * Q.Cs + 80 * Q.Cc +
    (1920 * (Q.Cc * (2 * C₁)) + 1280 * (Q.Cc * Cs * K.B₃)) with hAdef
  have hA₁ : 1 ≤ A := by linarith
  have hA₃ : 10 * Q.Cc * Q.Cs ≤ A := by linarith
  have hA₄ : 80 * Q.Cc ≤ A := by linarith
  have hA₅ : 1920 * (Q.Cc * (2 * C₁)) + 1280 * (Q.Cc * Cs * K.B₃) ≤ A := by linarith
  have hA₆ : 12 + 16 * max C 0 ≤ A := by linarith
  have hY : 0 ≤ 5 / 2 * (K.B₃ * B₈) := by positivity
  obtain ⟨c₄, hc₄, hb', hbp⟩ := hplaq a ha
  have hc₄₀ := hb'.pos
  -- the number `c`
  obtain ⟨c, hc, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <|
      (eventually_const_mul_le_nhdsGT_zero 1 hc₁).and <|
      (eventually_const_mul_le_nhdsGT_zero 1 hc₄₀).and <|
      (eventually_const_mul_le_nhdsGT_zero (5 / 2 * (K.B₃ * B₈) + C₁) hc₂).and <|
      (eventually_const_mul_le_nhdsGT_zero (A₂ * (5 / 2 * (K.B₃ * B₈) + C₁)) ha).and <|
      (eventually_const_mul_le_nhdsGT_zero 1 hc₂).and <|
      (eventually_const_mul_le_nhdsGT_zero A₂ ha).and <|
      (eventually_const_mul_le_nhdsGT_zero (16 * C₁) (lt_min ha hs₀)).and <|
      (eventually_const_mul_le_nhdsGT_zero (5 / 2 * B₈) (by positivity : 0 < 2 * a)).and <|
      (eventually_const_mul_le_nhdsGT_zero 1 (lt_min hr₀ ha)).and
      (eventually_const_mul_le_nhdsGT_zero 4
        (by positivity : 0 < 8 * Q.Cs * K.B₃ * Q.aCirc))).exists
  replace hc : 0 < c := hc
  rw [one_mul] at h₁ h₂ h₅ h₉
  refine ⟨c, hc, ?_⟩
  intro S hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hκ hPa hsm q hq hqε V hbox hV θ F hθ hF
  have hn := ℓ.ord_le
  have hold : P.oldOrder n ≤ n := P.oldOrder_le n
  have hε := S.ε_pos n hn
  have hκ₀ : 0 < 𝔫.κs := hnum.κs_eq ▸ S.κs_pos
  have hκ' : 𝔫.κs ≤ 1 / 4 := hnum.κs_eq ▸ hκ
  have hM : (1 : ℝ) ≤ S.M := by exact_mod_cast Nat.one_le_pow _ _ S.L_pos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hPa₀ := P.aStar_pos
  -- (K1)
  have hM7 : (S.M : ℝ) ^ 7 * S.ε n ≤ c :=
    (le_add_of_nonneg_right (P.δ'_pos n).le).trans <|
      (le_mul_of_one_le_left (by have := P.δ'_pos n; positivity) hA₁).trans
        (hsm.K1.trans (min_le_right _ _))
  have hM6 : (S.M : ℝ) ^ 6 * S.ε n ≤ c :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le).trans hM7
  have hq₀ : 0 ≤ q := hq ▸ by positivity
  have hqc : q ≤ c := by
    refine le_trans ?_ hM7
    rw [hq]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))) hε.le
  have h16 := hsm.isBoxSmall.pow_sixteen_mul_ε_le
  have h5 := hsm.isBoxSmall.pow_five_mul_R_mul_ε_le
  -- the plaquettes of `V` in `X`
  have hVsm : S.PlaqSmallOn n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) (5 / 2 * S.ε n) V := by
    rw [𝔫.regionTest_of_ne_zero (Nat.one_le_iff_ne_zero.1 hX.one_le), hnum.ε_eq n le_rfl] at hV
    exact hX.plaqSmallOn_of_testProduct_ne_zero h𝔫.parameterBounds hsm.isBoxSmall.seven_le_R hκ₀
      hκ' hε hV
  -- the data
  set V₀ := ℓ.boxReferenceData P X 𝔫 1 (c₉ * (S.M : ℝ)⁻¹ ^ 10) V
  obtain ⟨W, hW⟩ : ∃ W, W = hX.lastStageRoomData hL V₀ F V := ⟨_, rfl⟩
  refine ⟨W, fun b hb ↦ ?_, fun i hi b _ hc hin ↦ hW ▸
    Label.IsSmallOld.lastStageRoomData_apply_of_lt hi hin fun _ ↦ hc, ?_⟩
  · rw [hW]
    refine Label.IsSmallOld.lastStageRoomData_apply_self fun h ↦
      (Label.mem_offBoxBonds.1 hb).2 ?_
    exact Scales.bondsMeeting_mono sdiff_subset ((hX.mem_boxBonds hL).1 h).2.1
  -- the reference field
  obtain ⟨⟨ϑ, hϑ, B', hfields⟩, hVW⟩ := hstage S.toCubeSystem hL 𝔫 h𝔫 h𝔱 n ℓ P X hX (S.ε n) q hε
    hq (h16.trans h₁) (h5.trans h₁) V hVsm _ F hF W hW
  have hϑ₀ := hfields.ϑ_nonneg
  have hδ₀ := hfields.δ_nonneg
  have hC₁q : C₁ * q ≤ C₁ * c := mul_le_mul_of_nonneg_left hqc hC₁₀.le
  have h₇' := le_min_iff.1 h₇
  have hα : K.B₃ * B₈ * (S.M : ℝ) ^ 6 * (5 / 2 * S.ε n) ≤ 5 / 2 * (K.B₃ * B₈) * c := by
    linarith only [mul_le_mul_of_nonneg_left hM6 hY]
  have hα' : K.B₃ * B₈ * (S.M : ℝ) ^ 6 * (5 / 2 * S.ε n) ≤ 2 * K.B₃ * P.aStar := by
    rw [hPa]
    linarith only [mul_le_mul_of_nonneg_left h₈ hB₃.le, mul_le_mul_of_nonneg_left hM6 hB₃.le,
      mul_le_mul_of_nonneg_left hM6 (mul_pos hB₃ hB₈).le]
  -- the data `D_h`
  set θ' := max θ q
  have hθ'₀ : 0 ≤ θ' := hq₀.trans (le_max_right _ _)
  have hθ'c : θ' ≤ c := max_le hθ hqc
  have hF' := hF.mono (ENNReal.ofReal_le_ofReal (le_max_left θ q)) le_rfl
  have hdev := fun i (hi : i ≤ S.k) b (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi) hbH ↦
    hW ▸ hX.bondDeviation_boxHalfData_lastStageRoomData_le hL (V₀ := V₀) (V := V) hF' hb hbH
  -- the data are regular
  have hD := hreg₂ h𝔫 hfields (hα.trans (by linarith only [h₃, mul_nonneg hC₁₀.le hc.le]))
    (hC₁q.trans (by linarith only [h₃, mul_nonneg hY hc.le])) hθ'₀
    (hθ'c.trans h₅) hVW fun i hi b hb hbH ↦ (hdev i hi b hb hbH).1
  have hθa : A₂ * θ' ≤ P.aStar :=
    (mul_le_mul_of_nonneg_left hθ'c hA₂₀.le).trans (h₆.trans_eq hPa.symm)
  have hreg := hD.2.mono (ε₁' := 3 / 2 * P.aStar) <| max_le
    ((mul_le_mul_of_nonneg_left (add_le_add hα hC₁q) hA₂₀.le).trans
      (by linarith only [h₄, hPa, hPa₀]))
    (by linarith only [h₇'.1, hθa, hϑ, hC₁q, hPa])
  -- the smallness of the two comparisons
  have hsm₁ := hsmall hPa₀.le (hPa.trans_le haa) hα'
    (by linarith only [h₇'.2, hC₁q, hs₀] : C₁ * q ≤ s)
    (by linarith only [h₇'.2, hC₁q, hϑ, hs₀] : ϑ ≤ s)
  have hsm₂ := hsmall hPa₀.le (hPa.trans_le haa)
    (by linarith only [mul_pos hB₃ hPa₀] : K.B₃ * P.aStar ≤ 2 * K.B₃ * P.aStar)
    (by linarith only [h₇'.2, hC₁q, hϑ, hs₀] : 2 * (C₁ * q + ϑ) ≤ s) hs₀.le
  -- `eq:box-background-plaquettes`
  refine hfields.hasStageRoomAt (ε := S.ε) (b := max C 0 * (S.M : ℝ) ^ 6) (ρ := Q.δ₂ / 2)
    (A := A) (C' := 2 * C₁) hreg (hD.1.mono hθa) hVW hdev h𝔫 h𝔱 htwo hs hsm₁ hsm₂ hκ₀ hκ'
    (hsm.lastStageRoom hn hC (by linarith only [hA₆]) (by positivity) (by linarith only [hδ₂]))
    (S.ε_pos _ (hold.trans hn)) hnum.ε_eq hq₀ (le_max_right θ q)
    (hθ'c.trans (h₉.trans (min_le_left _ _)))
    (hθ'c.trans (h₉.trans ((min_le_right _ _).trans_eq hPa.symm)))
    (by linarith only [h₁₀, hθ'c, hqc]) (by positivity) (by linarith only [hϑ]) hA₄ hA₅ hqε
    (fun i hi hin ↦ by rw [← mul_assoc (Q.δ₂ / 8)]; exact hsm.K3 i hi hin)
    fun p hp ↦ hbox.plaqDev_boxReferenceField_le hX h𝔫 h𝔱
      (hPa ▸ hbp.mono hbp.pos le_rfl (le_max_left _ 0)) hnum hκ hsm h₂ (by linarith only [hδ₂])
      hA₃ 1 hp

/-! ### The numbers of the last stage -/

/-- **The last stage has room at old data near `1` below the bound `γ₀` of the couplings** (Core,
`def:treated-components`, `prop:last-tests`, `sec:constants`), at the numbers `K` of
`thm:minimiser`, the block size `M_c = L^{eMc}`, and the constants `a_⋆`, `a`, `β` and `M`.  Let `S`
be an admissible system with a last coupling of at most `γ₀`, with the numbers of the operation as
in `IsPreparatoryConstants`, and let `X` be small and old.  There is `η > 0` with the following
property.  Let the test function `χ_n` of the cubes of `X` not vanish at `V`, and let the old data
`F` be within `δ̄_n` of `1`, and within `η` off the old region (`Label.IsOldDataNear`).  Then there
are data `W` which are `V` on the bonds of the order `n` off the box and `F` on the old bonds of `X`
which no stage writes, at which the last stage `m = N` has room with the constant `3/2 a_⋆`. -/
def MinimiserConstants.IsLastStageRoomConstants (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (aStar : ℝ) (a : AdmissibleConstants)
    (β : ℝ) (M : ℕ) (γ₀ : ℝ) : Prop :=
  ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ →
  ∀ (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G),
    𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
  ∀ (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams)
    (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X),
    𝔫.HasSystemNumbers n → P.β = β → S.κs ≤ P.β / 4 → P.aStar = aStar →
    P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
  ∃ η > (0 : ℝ≥0∞), ∀ V : GField G (S.cellNum n),
    𝔫.toHistoryTests.regionTest n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) V ≠ 0 →
  ∀ F : Data G S.toScales,
    ℓ.IsOldDataNear P X (ENNReal.ofReal (a.cascadeThreshold S.L ĝ n)) η F →
  ∃ W : Data G S.toScales,
    (∀ b ∈ ℓ.offBoxBonds P X, W n b.1 b.2 = V b.1 b.2) ∧
    (∀ i (_ : i ≤ S.k), ∀ b : Fin 4 × Site (S.cellNum i),
      (⟨i, b⟩ : S.toScales.Bond) ∈ ℓ.dataBonds X →
      .inl ⟨i, b⟩ ∉ ℓ.stageChainIndex P.toOperationParams X n → i < n →
        W i b.1 b.2 = F i b.1 b.2) ∧
    hX.HasStageRoomAt hL 𝔫 P.depth (3 / 2 * P.aStar) W

/-- The bound of the couplings may be lowered. -/
theorem MinimiserConstants.IsLastStageRoomConstants.mono {aStar : ℝ} {a : AdmissibleConstants}
    {β : ℝ} {M : ℕ} {γ₀ γ₁ : ℝ} (h : K.IsLastStageRoomConstants hr hG eMc aStar a β M γ₀)
    (hγ : γ₁ ≤ γ₀) : K.IsLastStageRoomConstants hr hG eMc aStar a β M γ₁ :=
  fun S ĝ hS hM hg ↦ h S ĝ hS hM (hg.trans hγ)

/-- **The room of the last stage for some bound `γ` of the couplings in `def:admissible` gives it
for every smaller one** (`ParameterSystem.IsAdmissible.withGamma`): the depth and the thresholds
`δ'_i` and `δ̄_n` do not read `γ`. -/
theorem MinimiserConstants.IsLastStageRoomConstants.withGamma {aStar : ℝ}
    {a : AdmissibleConstants} {β : ℝ} {M : ℕ} {γ₀ : ℝ}
    (h : K.IsLastStageRoomConstants hr hG eMc aStar a β M γ₀) {γ : ℝ} (hγ : 0 < γ)
    (hle : γ ≤ a.γ) : K.IsLastStageRoomConstants hr hG eMc aStar (a.withGamma γ hγ) β M γ₀ :=
  fun S ĝ hadm ↦ h S ĝ (hadm.withGamma a.γ_pos (hadm.ref_k_le_gamma.trans hle))

/-- **The numbers of `IsLastStageRoomConstants` exist** (Core, `def:treated-components`,
`prop:last-tests`, `lem:last-tests-conditions`, `sec:constants`): for the numbers `K` of
`thm:minimiser` beyond thresholds and every large block size `M_c` there is a bound `a₀ > 0` of
`a_⋆`, and for every large `M`, all `a_⋆ ≤ a₀`, all constants `a` of `def:admissible` with `p₀ > 0`
and all `β > 0` there is `γ₀ > 0`. -/
theorem MinimiserConstants.eventually_exists_isLastStageRoomConstants [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime (G := G) L hr hG, ∀ᶠ eMc in atTop,
      ∃ a₀ > (0 : ℝ), ∀ᶠ M : ℕ in atTop, ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
        ∀ a : AdmissibleConstants, 0 < a.p₀ → ∀ β : ℝ, 0 < β → ∃ γ₀ > (0 : ℝ),
          K.IsLastStageRoomConstants hr hG eMc aStar a β M γ₀ := by
  filter_upwards [eventually_exists_boxPairNumbers hr hG hL,
    eventually_exists_hasSupportMovedMinimiser hr hG (by omega) le_rfl,
    eventually_exists_twoMinimisersComparison hr hG, eventually_exists_isBoxEntryConstants hr hG]
    with K ⟨hK, hbox⟩ ⟨Kd', _, hS⟩ ⟨Kd, _, htwo⟩ hentry
  filter_upwards [hbox, htwo, hentry] with eMc ⟨hMc, ⟨b⟩⟩ ⟨Q, _, _, _, htwo⟩ hentry
  obtain ⟨a₀, ha₀, A, hA, H⟩ := htwo.exists_hasStageRoomAt hL hK hS hMc b.isFreeDataConstants
    b.isBoxGeneralConstants
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hδ : 0 < Q.δ₂ / 8 := by have := Q.δ₂_pos; positivity
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 _ hδ).const_mul A).comp
    tendsto_natCast_atTop_atTop
  rw [mul_zero] at hlim
  refine ⟨a₀, ha₀, ?_⟩
  filter_upwards [hlim.eventually (ge_mem_nhds one_pos)] with M hM aStar ha haa a hp₀ β _
  have e : (M : ℝ) ^ (6 : ℝ) = (M : ℝ) ^ 6 := by exact_mod_cast Real.rpow_natCast (M : ℝ) 6
  rw [Function.comp_apply, e, neg_mul, ← mul_assoc] at hM
  obtain ⟨c, hc, H⟩ := H aStar ha haa
  obtain ⟨γ₁, hγ₁, h₁⟩ := a.exists_isLastTestsSmall hp₀.le (by omega : 1 < L) hA₀ hδ hc ha hM
  obtain ⟨γ₂, hγ₂, h₂⟩ := a.exists_mul_startDepth_le hp₀.le (by omega : 1 < L) M hA₀
  obtain ⟨γ₃, hγ₃, h₃⟩ := hentry a
  obtain ⟨γ₄, hγ₄, h₄⟩ := (eventually_mem_nhdsWithin.and (a.eventually_forall_ref
    ((eventually_mem_set.2 (Ioo_mem_nhdsGT zero_lt_one)).and
      ((tendsto_couplingThreshold (a.cascadeCoeff L * a.A₀) (a.p₀ + a.cascadeExponent L)).eventually
        (ge_mem_nhds hc))))).exists
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄), ?_⟩
  intro S ĝ hadm hSM hg hL' 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum _ hκ hPa hN hδ'
  simp only [le_min_iff] at hg
  have hn := ℓ.ord_le
  have hκ' : S.κs ≤ 1 / 4 := by linarith [P.β_le]
  have hM₀ : (0 : ℝ) < S.M := by exact_mod_cast pow_pos S.L_pos _
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hε := S.ε_pos n hn
  refine ⟨ENNReal.ofReal ((S.M : ℝ) ^ 7 * ((S.L : ℝ) ^ P.startDepth S.toCubeSystem n)⁻¹ * S.ε n),
    ENNReal.ofReal_pos.2 (by positivity), fun V hV F hF ↦ ?_⟩
  refine H S hL' 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hκ' hPa
    (h₁ hadm h𝔫.L_eq hSM hg.1.1 P hPa n hn hX.isActive hN (hδ' n le_rfl)) _ rfl
    (h₂ hadm h𝔫.L_eq hSM hg.1.2 P n hn hX.isActive hN) V
    (h₃ M S ĝ hadm hSM hg.2.1 hL' 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hκ' V hV) hV _ F ?_ hF
  obtain ⟨hg₁, h₅⟩ := h₄ hadm hg.2.2 n hn
  rwa [a.cascadeThreshold_eq_couplingThreshold hg₁.1 hg₁.2, h𝔫.L_eq]

end Main

end CoreLean.WilsonLoop
