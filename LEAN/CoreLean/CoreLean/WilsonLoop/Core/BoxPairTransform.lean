module

public import CoreLean.WilsonLoop.Core.BoxPairBackgroundNear
public import CoreLean.WilsonLoop.Core.BoxPairMatchedNear

/-!
# The gauge transformation of the box at a pair is near that at the real pair

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:first-configuration`: the
background `V^r_Λ[𝐔]` of the box is the transform by `hd⁻¹` of the field `F^d`, and `hd⁻¹ = e'h₀`
with `‖e' - 1‖ ≤ 6417B₈M⁷ε`, where `h₀` is the transformation of the field `F₀ = e^{iB(0)}V` of the
real pair, which has its values in `G`.

The transformations `h` and `h₀` put two small moves of `V` into the gauge of the tree `G_r`, and
`d` matches two small moves on the lines `𝗀_Λ`; the transformation which matches two small moves on
a forest is `e^{iZ}` with a small `Z` (`RootedForest.exists_forestMatch_moveC_eq`).

## Main definitions and statements

* `CubeTestParams.boxPairTransform`: the transformation `hd⁻¹`.
* `CubeTestParams.exists_boxPairField_apply_eq`: the field `F` is a small move of `V` on the bonds
  with an end in the box.
* `CubeTestParams.exists_boxPairField_outer_eq`: at the real pair `F` is a gauge field, and
  `V^r_Λ[U]` is its transform by `h₀`.
* `CubeTestParams.exists_boxPairTransform_eq`: `hd⁻¹ = e^{iE}h₀`.
* `MinimiserConstants.IsFreeDataConstants.exists_boxPairTransform`: the two for a component of a
  label, `‖E‖ ≤ 12800B₈M⁷ε`.

## References

* Core, `prop:first-configuration` (the proof), `prop:box-pair`(i) (the proof), `def:box-pair`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo RelativeAverage

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace CubeTestParams

variable {C : CubeSystem} {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ}
  {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s₀ : ℝ} {h : LatticeSymm (C.cellNum n)}
  {z : BoxPairCentre C n G}

variable (P 𝔱 n hn Z Λ s₀ h z) in
/-- **The transformation `hd⁻¹`** of the points of `T^{(n)}` in the box (Core, the proof of
`prop:first-configuration` and `def:chain-fields`): the one which takes `F^d` to the background
`V^r_Λ[𝐔]` (`boxPairTransform_smul`), for the averages `W = M^n(𝐔)`. -/
def boxPairTransform (W : Config N (C.cellNum n)) : GaugeTransform GLN (C.cellNum n) :=
  forestGauge (n := C.cellNum n) (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx)
    (gaugeTree h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n)))
    (P.boxPairMatchedField 𝔱 n hn Z Λ s₀ h z W)

/-- `hd⁻¹` is `1` outside the box. -/
theorem boxPairTransform_apply_of_notMem {W : Config N (C.cellNum n)} {x : Site (C.cellNum n)}
    (hx : x ∉ (C.cells n hn).pointsIn Λ) : P.boxPairTransform 𝔱 n hn Z Λ s₀ h z W x = 1 :=
  GaugeTransform.mem_trivialOff.1 (forestGauge_mem_trivialOff _) x (mt mem_coe.1 hx)

/-- **`V^r_Λ[𝐔] = (F^d)^{hd⁻¹}`** (Core, the proof of `prop:first-configuration`). -/
theorem boxPairTransform_smul (hR : C.IsFreeDataRegion n hn Z Λ) {W : Config N (C.cellNum n)} :
    P.boxPairTransform 𝔱 n hn Z Λ s₀ h z W • P.boxPairMatchedField 𝔱 n hn Z Λ s₀ h z W =
      P.boxPairBackground 𝔱 n hn Z Λ s₀ h z W :=
  forestGauge_boxPairMatchedField_smul hR

/-- **The field `F = e^{iB(B')}V` of the box is a small move of `V`** on the bonds with an end in
the box (Core, `def:box-pair`(i) with `prop:free-data`(iii)), for averages `W = e^{iB'}V` with
values of `B'` in `𝔤^c` and `‖B'‖_∞ ≤ ε`. -/
theorem exists_boxPairField_apply_eq
    (hf : ∃ Bf, P.IsFreeDataFamily 𝔱 n hn Z Λ s₀ z.outer z.outer z.outerRadius z.outerBound Bf)
    {W : Config N (C.cellNum n)} {ε : ℝ} (hε₀ : 0 ≤ ε) (hεr : ε ≤ z.outerRadius)
    (hε : ε < Real.log 2) (hW : G.IsMoveOn (C.outerBonds n hn Z Λ) z.outer.toConfig ε W)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsMeeting n hn Λ) :
    ∃ B ∈ G.lieC, ‖B‖ ≤ z.outerBound ∧
      P.boxPairField 𝔱 n hn Z Λ s₀ z W b.1 b.2 = expU (Complex.I • B) * z.outer b.1 b.2 := by
  obtain ⟨B', hB'ε, hWB⟩ := hW.exists_form P.hG hε₀
  have hrows : P.boxPairRows n hn Z Λ z W = B' := boxPairRows_of_eq_expU
    (fun c ↦ ((norm_le_pi_norm B' c).trans hB'ε).trans_lt hε) hWB
  set Bf := P.freeDataFamily 𝔱 n hn Z Λ s₀ z.outer z.outer z.outerRadius z.outerBound with hBf
  refine ⟨Bf B' ⟨b, hb⟩, (Bf B' ⟨b, hb⟩).2, (norm_le_pi_norm (Bf B') ⟨b, hb⟩).trans
    ((isFreeDataFamily_freeDataFamily hf).norm_le B' (hB'ε.trans hεr)), ?_⟩
  simp only [boxPairField, Prod.mk.eta, hb, dite_true, hrows, hBf]

/-- **The field of the box at the real pair** (Core, `prop:box-pair`(i): `F₀ = e^{iB(0)}V`): it is a
gauge field, `e^{iB}V` with `B` in `𝔤` and `‖B‖` at most the bound of the function `B(B')` on the
bonds with an end in the box, and `V` on the others. -/
theorem exists_boxPairField_outer_eq
    (hf : ∃ Bf, P.IsFreeDataFamily 𝔱 n hn Z Λ s₀ z.outer z.outer z.outerRadius z.outerBound Bf)
    (hε : 0 ≤ z.outerRadius) :
    ∃ Y : GField G (C.cellNum n),
      P.boxPairField 𝔱 n hn Z Λ s₀ z z.outer.toConfig = Y.toConfig ∧
      (∀ b ∈ C.bondsMeeting n hn Λ, ∃ B ∈ G.lie, ‖B‖ ≤ z.outerBound ∧
        Y.toConfig b.1 b.2 = expU (Complex.I • B) * z.outer.toConfig b.1 b.2) ∧
      ∀ b ∉ C.bondsMeeting n hn Λ, Y b.1 b.2 = z.outer b.1 b.2 := by
  have hv : GField.vary (C.outerBonds n hn Z Λ) (fun _ ↦ (⟨0, G.zero_mem_lie⟩ : G.lie)) 1 z.outer =
      z.outer := vary_const_zero _ _
  obtain ⟨B₀, hB₀, -, hY⟩ := exists_boxPairField_eq (z := z) hf
    (B' := fun _ ↦ (⟨0, G.zero_mem_lie⟩ : G.lie)) (fun _ ↦ by simpa using hε)
      (boxPairRows_vary fun _ ↦ by simpa using Real.log_pos one_lt_two)
  rw [hv] at hY
  refine ⟨_, hY, fun b hb ↦ ⟨B₀ ⟨b, hb⟩, (B₀ ⟨b, hb⟩).2, ?_, ?_⟩, fun b hb ↦
    GField.vary_of_notMem _ _ _ hb⟩
  · rw [hB₀]
    set Bf := P.freeDataFamily 𝔱 n hn Z Λ s₀ z.outer z.outer z.outerRadius z.outerBound
    refine (norm_le_pi_norm (Bf _) ⟨b, hb⟩).trans ((isFreeDataFamily_freeDataFamily hf).norm_le _
      ((pi_norm_le_iff_of_nonneg hε).2 fun _ ↦ ?_))
    exact norm_zero.trans_le hε
  · rw [GField.toConfig, GField.vary_of_mem _ _ _ hb]
    refine Units.ext ?_
    simp

/-- **The transformation from `F^d` to `V^r_Λ[𝐔]` is near that of the real pair** (Core, the proof
of `prop:first-configuration`: `hd⁻¹ = e'h₀`): let `W = e^{iB'}V` on the bonds of `T^{(n)}` in `Z`,
with values of `B'` in `𝔤^c` and `‖B'‖_∞ ≤ ε`, let `β` be at least `ε` and the bound of the function
`B(B')` of `prop:free-data`(iii), `2^{21} M β ≤ 1`, and let `Y` be the field of the box at the real
pair.  Then `hd⁻¹ = e^{iE}h₀` at every point, for the transformation `h₀` of `Y` into the gauge of
the tree, with values of `E` in `𝔤^c` and `‖E‖ ≤ 6400Mβ`. -/
theorem exists_boxPairTransform_eq (hR : C.IsFreeDataRegion n hn Z Λ)
    (hf : ∃ Bf, P.IsFreeDataFamily 𝔱 n hn Z Λ s₀ z.outer z.outer z.outerRadius z.outerBound Bf)
    {W : Config N (C.cellNum n)} {ε : ℝ} (hε₀ : 0 ≤ ε) (hεr : ε ≤ z.outerRadius)
    (hW : G.IsMoveOn (C.bondsWithin n hn Z) z.outer.toConfig ε W) {β : ℝ} (hεβ : ε ≤ β)
    (hβ : z.outerBound ≤ β) (hs : 2 ^ 21 * (C.M * β) ≤ 1) {Y : GField G (C.cellNum n)}
    (hY : ∀ b ∈ C.bondsMeeting n hn Λ, ∃ B ∈ G.lie, ‖B‖ ≤ z.outerBound ∧
      Y.toConfig b.1 b.2 = expU (Complex.I • B) * z.outer.toConfig b.1 b.2)
    (x : Site (C.cellNum n)) :
    ∃ E ∈ G.lieC, ‖E‖ ≤ 6400 * (C.M * β) ∧
      P.boxPairTransform 𝔱 n hn Z Λ s₀ h z W x = expU (Complex.I • E) *
      (forestGauge (K := G.carrier) (n := C.cellNum n)
        (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx)
        (gaugeTree h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n))) Y x).1 := by
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hβ₀ : 0 ≤ β := hε₀.trans hεβ
  have hβM : β ≤ C.M * β := le_mul_of_one_le_left hβ₀ hM
  -- the forms of the three moves of `V`
  have hF (b) : ∃ B, b ∈ C.bondsMeeting n hn Λ → (B ∈ G.lieC ∧ ‖B‖ ≤ β) ∧
      P.boxPairField 𝔱 n hn Z Λ s₀ z W b.1 b.2 = expU (Complex.I • B) * z.outer b.1 b.2 := by
    by_cases hb : b ∈ C.bondsMeeting n hn Λ
    · obtain ⟨B, hB, hBn, hBe⟩ := exists_boxPairField_apply_eq hf hε₀ hεr
        (by linarith [Real.log_two_gt_d9]) (hW.mono sdiff_subset le_rfl) hb
      exact ⟨B, fun _ ↦ ⟨⟨hB, hBn.trans hβ⟩, hBe⟩⟩
    · exact ⟨0, fun h ↦ (hb h).elim⟩
  have hF₀ (b) : ∃ B, b ∈ C.bondsMeeting n hn Λ → (B ∈ G.lieC ∧ ‖B‖ ≤ β) ∧
      Y.toConfig b.1 b.2 = expU (Complex.I • B) * z.outer b.1 b.2 := by
    by_cases hb : b ∈ C.bondsMeeting n hn Λ
    · obtain ⟨B, hB, hBn, hBe⟩ := hY b hb
      exact ⟨B, fun _ ↦ ⟨⟨lie_subset_lieC hB, hBn.trans hβ⟩, hBe⟩⟩
    · exact ⟨0, fun h ↦ (hb h).elim⟩
  have hF' (b) : ∃ B, b ∈ C.bondsMeeting n hn Λ → (B ∈ G.lieC ∧ ‖B‖ ≤ β) ∧
      W b.1 b.2 = expU (Complex.I • B) * z.outer b.1 b.2 := by
    by_cases hb : b ∈ C.bondsMeeting n hn Λ
    · obtain ⟨B, hB, hBn, hBe⟩ := hW b (hR.bondsMeeting_subset_bondsWithin hb)
      exact ⟨B, fun _ ↦ ⟨⟨hB, hBn.trans hεβ⟩, hBe⟩⟩
    · exact ⟨0, fun h ↦ (hb h).elim⟩
  choose B₁ h₁ using hF
  choose B₀ h₀ using hF₀
  choose B₂ h₂ using hF'
  obtain ⟨x₀, ℓv, hℓ, hℓ100, hbox⟩ := hR.exists_pointsIn_eq_box_le
  set T := gaugeTreeForestOfEqBox h hℓ hbox
  set T' := entryLinesForestOfEqBox h hℓ hbox
  have hT (b) (hb : b ∈ (gaugeTree h ((C.cells n hn).pointsIn Λ) :
      Set (Fin 4 × Site (C.cellNum n)))) : b ∈ C.bondsMeeting n hn Λ :=
    C.gaugeTree_pointsIn_subset_bondsMeeting _ _ hb
  have hT' (b) (hb : b ∈ (entryLines h ((C.cells n hn).pointsIn Λ) :
      Set (Fin 4 × Site (C.cellNum n)))) : b ∈ C.bondsMeeting n hn Λ :=
    Scales.entryLines_pointsIn_subset_bondsMeeting _ _ (mem_coe.1 hb)
  -- `h₀⁻¹h` and `d` match two moves each
  obtain ⟨Z₁, hZ₁, hZ₁n, hZ₁e⟩ := T.exists_forestMatch_moveC_eq (D := 400 * C.M)
    (X := fun μ x ↦ B₁ (μ, x)) (X' := fun μ x ↦ B₀ (μ, x)) P.hG z.outer
    (fun x hx ↦ (gaugeTreeForestOfEqBox_height_lt h hℓ hbox hℓ100 hx).trans_eq (by ring)) hβ₀
    (fun b hb ↦ (h₁ b (hT b hb)).1) (fun b hb ↦ (h₀ b (hT b hb)).1) (by push_cast; linarith) x
  obtain ⟨Z₂, hZ₂, hZ₂n, hZ₂e⟩ := T'.exists_forestMatch_moveC_eq (D := 100 * C.M)
    (X := fun μ x ↦ B₁ (μ, x)) (X' := fun μ x ↦ B₂ (μ, x)) P.hG z.outer
    (fun x hx ↦ entryLinesForestOfEqBox_height_lt h hℓ hbox hℓ100 (mem_coe.1 hx)) hβ₀
    (fun b hb ↦ (h₁ b (hT' b hb)).1) (fun b hb ↦ (h₂ b (hT' b hb)).1) (by push_cast; linarith) x
  rw [← forestMatch_congr T (fun b hb ↦ (h₁ b (hT b hb)).2) fun b hb ↦ (h₀ b (hT b hb)).2] at hZ₁e
  rw [← forestMatch_congr T' (fun b hb ↦ (h₁ b (hT' b hb)).2)
    fun b hb ↦ (h₂ b (hT' b hb)).2] at hZ₂e
  -- the transformation of the real field has unitary values
  set u : GLN := (forestGauge (K := G.carrier) (n := C.cellNum n)
    (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx)
    (gaugeTree h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n))) Y x).1 with hu
  have huG : u ∈ G.carrier := Subtype.prop _
  have hu' : forestGauge (n := C.cellNum n) (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx)
      (gaugeTree h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n))) Y.toConfig x =
        u := by
    exact (congrArg (fun v : GaugeTransform GLN (C.cellNum n) ↦ v x)
      ((forestGauge_eq T Y.toConfig).trans (T.transform_map G.carrier.subtype Y))).trans
        (congrArg (fun v : GaugeTransform G.carrier (C.cellNum n) ↦ (v x).1)
          (forestGauge_eq T Y).symm)
  obtain ⟨E, hE, hEe, hEn⟩ := exists_exp_prod_lieC P.hG [Ad u Z₁, -Ad u Z₂]
    (s := 1600 * (C.M * β)) (by positivity)
    (by
      push_cast at hZ₁n hZ₂n
      simpa using ⟨(SmallPlaquettes.norm_Ad_unitary G huG _).trans_le (hZ₁n.trans (by linarith)),
        (SmallPlaquettes.norm_Ad_unitary G huG _).trans_le (hZ₂n.trans (by linarith))⟩)
    (by simpa using ⟨GaugeGroup.Ad_mem_lieC_of_mem huG hZ₁,
      lieC_neg (GaugeGroup.Ad_mem_lieC_of_mem huG hZ₂)⟩) (by norm_num; linarith)
  refine ⟨E, hE, hEn.trans_eq (by norm_num [List.length]; ring), ?_⟩
  have hd : P.boxPairMatch 𝔱 n hn Z Λ s₀ h z W x = expU (Complex.I • Z₂) := hZ₂e
  have hh : forestGauge (n := C.cellNum n) (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx)
      (gaugeTree h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n)))
      (P.boxPairField 𝔱 n hn Z Λ s₀ z W) x = u * expU (Complex.I • Z₁) := by
    exact (mul_inv_cancel_left u _).symm.trans (congrArg (u * ·)
      ((congrArg (fun v ↦ v⁻¹ * _) hu'.symm).trans hZ₁e))
  rw [boxPairTransform, forestGauge_boxPairMatchedField hR, GaugeTransform.mul_apply,
    GaugeTransform.inv_apply, hd, hh, hEe]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, smul_neg,
    ← expU_inv, ← Ad_smul, expU_Ad]
  group

end CubeTestParams

/-- **The transformation `hd⁻¹` for a component of a label** (Core, the proof of
`prop:first-configuration`): `CubeTestParams.boxPairTransform` for the regions `X ⊃ Λ_X`. -/
abbrev Label.boxPairTransformAt {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)
    (z : BoxPairCentre C n G) (W : Config N (C.cellNum n)) : GaugeTransform GLN (C.cellNum n) :=
  𝔫.cubeTest.boxPairTransform 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W

/-- **The box of a component at the real pair and the transformation `hd⁻¹ = e'h₀`** (Core, the
proof of `prop:first-configuration`): let `c₉`, `B₈` be numbers of `prop:free-data`.  There is
`c > 0` such that for a small and old component `X` of a label, `ε > 0` with `M^{16} ε ≤ c` and
`M⁵ R_n ε ≤ c`, and a gauge field `V` whose plaquettes in `X` are at most `ε`, there are a gauge
field `Y`, the `F₀` of the Core, and a gauge transformation `h₀` of the points of the box with
values in `G` such that

* `Y = e^{iB}V` with `B` in `𝔤`, `‖B‖ ≤ 2B₈M⁶ε`, on the bonds with an end in the box;
* `V^r_Λ[U] = Y^{h₀}`;
* for a configuration `W` which is `e^{iB'}V` on the bonds of `T^{(n)}` in `X`, with values of `B'`
  in `𝔤^c` and `‖B'‖_∞ ≤ ε`, `hd⁻¹ = e^{iE}h₀` at every point, with values of `E` in `𝔤^c` and
  `‖E‖ ≤ 12800B₈M⁷ε`. -/
theorem MinimiserConstants.IsFreeDataConstants.exists_boxPairTransform [NeZero N]
    {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {eMc : ℕ} {c₉ B₈ : ℝ} (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) :
    ∃ c : ℝ, 0 < c ∧ ∀ (C : CubeSystem) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld P.toOperationParams X →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
      ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (ρ B₆ : ℝ),
      ∃ (Y : GField G (C.cellNum n)) (h₀ : GaugeTransform G.carrier (C.cellNum n)),
        (∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X),
          ∃ B ∈ G.lie, ‖B‖ ≤ 2 * B₈ * (C.M : ℝ) ^ 6 * ε ∧
            Y.toConfig b.1 b.2 = expU (Complex.I • B) * V.toConfig b.1 b.2) ∧
        (∀ x ∉ (C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox P.toOperationParams X), h₀ x = 1) ∧
        ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
          (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε V) V.toConfig = (h₀ • Y).toConfig ∧
        ∀ W : Config N (C.cellNum n),
        G.IsMoveOn (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) V.toConfig ε W →
        ∀ x, ∃ E ∈ G.lieC, ‖E‖ ≤ 12800 * B₈ * (C.M : ℝ) ^ 7 * ε ∧
          ℓ.boxPairTransformAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε V) W x =
              expU (Complex.I • E) * (h₀ x : GLN) := by
  have hB₈ := hc.one_le
  have hc₉ := hc.pos
  refine ⟨min (c₉ / (2 * B₈)) (1 / (2 ^ 22 * B₈)), by positivity, ?_⟩
  intro C 𝔫 h𝔫 hM₂ n ℓ P X hX ε hε h16 h5 V hV R ρ B₆
  have h₁ : min (c₉ / (2 * B₈)) (1 / (2 ^ 22 * B₈)) * (2 * B₈) ≤ c₉ :=
    (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have h₂ : min (c₉ / (2 * B₈)) (1 / (2 ^ 22 * B₈)) * (2 ^ 22 * B₈) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set c := min (c₉ / (2 * B₈)) (1 / (2 ^ 22 * B₈))
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hR := hX.isFreeDataRegion
  have hf := (hc.property C h𝔫.L_eq h𝔫.eMc_le_mT hM₂ 𝔫.𝔱 n ℓ.ord_le hX.one_le _ _
    hR V V (2 * ε) (GField.self_mem_extensions _ V) (hV.mono (by linarith))
    (by nlinarith) (by nlinarith)).holomorphic
  rw [← h𝔫.cubeTest_eq] at hf
  set z := ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε V
  have hr₀ : ε ≤ z.outerRadius := by change ε ≤ 2 * ε; linarith
  have hb : z.outerBound = 2 * B₈ * (C.M : ℝ) ^ 6 * ε := by
    change B₈ * (C.M : ℝ) ^ 6 * (2 * ε) = _
    ring
  obtain ⟨Y, hY, hYm, -⟩ := CubeTestParams.exists_boxPairField_outer_eq (z := z) hf
    (hε.le.trans hr₀)
  obtain ⟨T⟩ := hR.nonempty_gaugeTreeForest (LatticeSymm.ofSignedPerm R)
  refine ⟨Y, forestGauge (K := G.carrier) (n := C.cellNum n) _
    (↑(gaugeTree (m := C.cellNum n) (LatticeSymm.ofSignedPerm R) ((C.cells n ℓ.ord_le).pointsIn
      (ℓ.treatedBox P.toOperationParams X))) : Set (Fin 4 × Site (C.cellNum n))) Y,
    fun b hb' ↦ ?_, fun x hx ↦
    GaugeTransform.mem_trivialOff.1 (forestGauge_mem_trivialOff _) x (mt mem_coe.1 hx), ?_,
    fun W hW x ↦ ?_⟩
  · rw [← hb]
    exact hYm b hb'
  · have e : z.outer.toConfig = V.toConfig := rfl
    rw [← e]
    refine (congrArg (fun F ↦ forestGauge (K := GLN) (n := C.cellNum n) _ _ F • F) hY).trans ?_
    rw [GField.toConfig_smul]
    exact congrArg (· • Y.toConfig) ((forestGauge_eq T Y.toConfig).trans
      ((T.transform_map G.carrier.subtype Y).trans
        (congrArg (GaugeTransform.map G.carrier.subtype) (forestGauge_eq T Y).symm)))
  · have h7 : (C.M : ℝ) ^ 7 * ε ≤ c :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le).trans h16
    have hMβ : (C.M : ℝ) * (2 * B₈ * (C.M : ℝ) ^ 6 * ε) = 2 * B₈ * ((C.M : ℝ) ^ 7 * ε) := by ring
    have h6 : 1 ≤ B₈ * (C.M : ℝ) ^ 6 := one_le_mul_of_one_le_of_one_le hB₈ (one_le_pow₀ hM)
    obtain ⟨E, hE, hEn, hEe⟩ := CubeTestParams.exists_boxPairTransform_eq (z := z)
      (h := LatticeSymm.ofSignedPerm R) hR hf hε.le hr₀ hW
      (β := 2 * B₈ * (C.M : ℝ) ^ 6 * ε) (by nlinarith) hb.le (by
        rw [hMβ]
        calc _ = (C.M : ℝ) ^ 7 * ε * (2 ^ 22 * B₈) := by ring
          _ ≤ c * (2 ^ 22 * B₈) := by gcongr
          _ ≤ 1 := h₂) hYm x
    exact ⟨E, hE, hEn.trans_eq (by rw [hMβ]; ring), hEe⟩

end CoreLean.WilsonLoop
