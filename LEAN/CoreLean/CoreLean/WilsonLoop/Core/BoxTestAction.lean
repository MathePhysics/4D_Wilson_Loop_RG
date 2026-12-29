module

public import CoreLean.WilsonLoop.Core.BoxFluctuationSize
public import CoreLean.WilsonLoop.Core.BoxHalfRegular
public import CoreLean.WilsonLoop.Core.BoxOuterLower
public import CoreLean.WilsonLoop.Core.BoxTestSmall
public import CoreLean.WilsonLoop.Core.StageTestAction
public import CoreLean.WilsonLoop.Core.WilsonTermsOfTerm

/-!
# A failed test of the box

* `Label.IsSmallOld.boxBonds_outer_or_inner`: the outer and the inner bonds of the box.
* `Label.IsSmallOld.boxShellActionWeight_eq_zero_of_mem_nearSites`: the weight `ζ` near the old region and the boundary.
* `HasSupportMovedMinimiser.exists_le_regionAction_of_boxFluctuationTest_eq_zero`: Core, `lem:box-test-action`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SequenceIndex RegularAverages GaugeGroup RetainedVariational LatticePath

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- **The outer and the inner bonds of the box** (Core, `lem:box-test-action`, the two cases): a bond of `𝐁_0` lies in a layer above `h + 2` and has no end in the box of the layer `h + 3`, or it lies
in a layer up to `h + 3` and has both ends in the box. -/
theorem boxBonds_outer_or_inner {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.boxBonds hL i hi) :
    (P.oldOrder n + 2 < i ∧ (C.cells i hi).centre b.2 ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 3) ∧ (C.cells i hi).centre (b.2 + unit _ b.1) ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 3)) ∨
      (i ≤ P.oldOrder n + 3 ∧ (C.cells i hi).centre b.2 ∈ ℓ.treatedBox P.toOperationParams X ∧ (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.treatedBox P.toOperationParams X) := by
  have hn3 : P.oldOrder n + 2 < n := by
    have h1 := hX.isActive.oldOrder_lt_baseOrder
    have h2 := hX.isActive.baseOrder_add_one_lt
    omega
  have hLN := hX.oldOrder_add_depth
  -- the boxes of two layers are separated by a cell
  have hsep : ∀ j, P.oldOrder n ≤ j → j ≤ n → DistGE (C.L ^ (j + 1) + 1) (ℓ.boxQ P.toOperationParams X j) (ℓ.boxQ P.toOperationParams X (j + 1))ᶜ := fun j hj hjn => by
    have h := hX.distGE_boxShell_succ hL (q := n - j) (by omega)
    rw [show n - (n - j) + 1 = j + 1 by omega] at h
    have e₁ : ℓ.boxQ P.toOperationParams X j = ℓ.boxShell P.toOperationParams X (n - j + 1) := by unfold Label.boxQ; congr 1; omega
    have e₂ : ℓ.boxQ P.toOperationParams X (j + 1) = ℓ.boxShell P.toOperationParams X (n - j) := by unfold Label.boxQ; congr 1; omega
    rw [e₁, e₂]
    exact h
  have hd : dinf ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) ≤ C.L ^ i := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
  have hd' := (dinf_comm ((C.cells i hi).centre (b.2 + unit _ b.1)) ((C.cells i hi).centre b.2)).trans_le hd
  obtain ⟨hhi, hin, hc⟩ := hX.mem_boxBonds_cases hL hb
  -- an end in the box of the layer `h + 3` of a bond of a layer above `h + 3` has the other end in the box of the layer
  have key : ∀ y z : Site C.size, dinf y z ≤ C.L ^ i → P.oldOrder n + 2 < i → y ∈ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 3) → z ∉ ℓ.boxQ P.toOperationParams X i →
      i ≤ P.oldOrder n + 3 ∧ y ∈ ℓ.boxQ P.toOperationParams X i ∧ z ∈ ℓ.boxQ P.toOperationParams X (i + 1) := fun y z hyz hih hy hz => by
    have hi3 : i ≤ P.oldOrder n + 3 := by
      by_contra h
      have h1 := hsep (i - 1) (by omega) (by omega) y (hX.boxQ_mono (by omega) hy) z (mem_compl.2 (by rwa [show i - 1 + 1 = i by omega]))
      rw [show i - 1 + 1 = i by omega] at h1
      omega
    have hyi : y ∈ ℓ.boxQ P.toOperationParams X i := hX.boxQ_mono (by omega) hy
    refine ⟨hi3, hyi, by_contra fun h => ?_⟩
    have h1 := hsep i hhi hin y hyi z (mem_compl.2 h)
    have h2 := Nat.pow_le_pow_right C.L_pos (Nat.le_succ i)
    simp only [Nat.succ_eq_add_one] at h2
    omega
  have hin' : ∀ {j : ℕ}, ∀ y ∈ ℓ.boxQ P.toOperationParams X j, y ∈ ℓ.treatedBox P.toOperationParams X := fun y hy => hX.boxQ_subset_treatedBox _ hy
  have hor : ∀ {p q r : Prop}, (p → ¬q ∨ r) → (p → q → r) := fun h hp hq => (h hp).resolve_left (not_not.2 hq)
  by_cases hih : P.oldOrder n + 2 < i
  · -- one end off the box of the layer `i`
    have hoff : (C.cells i hi).centre b.2 ∉ ℓ.boxQ P.toOperationParams X i ∨ (C.cells i hi).centre (b.2 + unit _ b.1) ∉ ℓ.boxQ P.toOperationParams X i := by
      rcases hc with h | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
      · exact Or.inl fun h' => (mem_sdiff.1 (mem_bondsIn.1 h).1).2 (Scales.mem_pointsAt.2 h')
      · exact Or.inl fun h' => (mem_sdiff.1 h).2 (Scales.mem_pointsAt.2 h')
      · exact Or.inr fun h' => (mem_sdiff.1 h).2 (Scales.mem_pointsAt.2 h')
      · exact Or.inr fun h' => h (hin' _ h')
      · exact Or.inl fun h' => h (hin' _ h')
    by_cases h₁ : (C.cells i hi).centre b.2 ∈ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 3)
    · obtain ⟨g₁, g₂, g₃⟩ := key _ _ hd hih h₁ (hoff.resolve_left (not_not.2 (hX.boxQ_mono (by omega) h₁)))
      exact Or.inr ⟨g₁, hin' _ g₂, hin' _ g₃⟩
    · by_cases h₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 3)
      · obtain ⟨g₁, g₂, g₃⟩ := key _ _ hd' hih h₂ (hoff.resolve_right (not_not.2 (hX.boxQ_mono (by omega) h₂)))
        exact Or.inr ⟨g₁, hin' _ g₃, hin' _ g₂⟩
      · exact Or.inl ⟨hih, h₁, h₂⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rcases hc with h | ⟨-, ⟨h, h'⟩ | ⟨h, h'⟩⟩ | ⟨h, -⟩
    · obtain ⟨h1, h2⟩ := mem_bondsIn.1 h
      exact ⟨hin' _ (Scales.mem_pointsAt.1 (mem_sdiff.1 h1).1), hin' _ (Scales.mem_pointsAt.1 (mem_sdiff.1 h2).1)⟩
    · exact ⟨hin' _ (Scales.mem_pointsAt.1 (mem_sdiff.1 h).1), hin' _ (Scales.mem_pointsAt.1 h')⟩
    · exact ⟨hin' _ (Scales.mem_pointsAt.1 h), hin' _ (Scales.mem_pointsAt.1 (mem_sdiff.1 h').1)⟩
    · omega

include hX in
omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- **The weight `ζ` vanishes on the near plaquettes** (Core, `lem:box-test-action`, step (6)): those based in `W_h`, and those based near the complement of `X`. -/
theorem boxShellActionWeight_eq_zero_of_mem_nearSites {p : Site C.size × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) (h : p.1 ∈ ℓ.nearSites X P.toOperationParams) :
    ℓ.boxShellActionWeight P.toOperationParams X p = 0 := by
  obtain ⟨hpX, h⟩ := mem_filter.1 h
  rw [Label.boxShellActionWeight]
  rcases h with h | h
  · rw [hX.boxOldActionWeight_eq_one hp (mem_plaqCorners_self _ _ _) (oldNbhd_mono (by norm_num) h), sub_self, mul_zero]
  · rw [mem_wilsonInnerSites, not_and] at h
    have h := h hpX
    push Not at h
    obtain ⟨y, hy, hd⟩ := h
    rw [boxActionWeight_eq_zero_of_dinf_le (mem_plaqCorners_self _ _ _) (mem_compl.1 hy), zero_mul]
    have h1 : (2 * dinf p.1 y : ℝ) ≤ (C.M * C.R n * C.L ^ n : ℕ) := by exact_mod_cast hd.le
    have h2 : (0 : ℝ) ≤ (C.M * C.R n * C.L ^ n : ℕ) := Nat.cast_nonneg _
    linarith only [h1, h2]

end Label.IsSmallOld

/-- **A failed test of the box** (Core, `lem:box-test-action`): let the data `W = V^{(N)}` of the last stage be regular with `4L²δ̄_n`, let the tests of `V_n` hold, and let `χ' = 0`. Let the plaquettes of `U` near the
box and outside the box of the layer `h` be at most `2B₃·4L²δ̄_n(a₀/a_h)²`, with the averages `W` on the bonds of the layers of the last stage near the box, and let the action of the last stage be at most that of `U` outside `Z = Z_h ∩ X`, the action near the old region and the boundary, and `η`
(`Label.IsSmallOld.action_le_component`). Then for small couplings `c₀(δ'_n)²/K'⁴ ≤ A(χ_{X∖Z}, U) + η`, where the boxes of the layers have at most `K'` points on a side. -/
theorem HasSupportMovedMinimiser.exists_le_regionAction_of_boxFluctuationTest_eq_zero (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Q : LocalisedBackgroundConstants}
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc) {cb δb Cb : ℝ} (hcb : 0 < cb) (hδb : 0 < δb) (hCb : 0 ≤ Cb)
    (hbond : K.BondComparison hr hG eMc cb δb Cb) :
    ∃ a₀ c₀ : ℝ, 0 < a₀ ∧ 0 < c₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → ∀ (a : AdmissibleConstants) (M : ℕ), 0 ≤ a.p₀ → 0 ≤ a.p₁ → 0 ≤ a.q₁ → ∃ γ₀ > (0 : ℝ),
      ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ → ∀ (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G), 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams) (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X),
      𝔫.HasSystemNumbers n → S.κs ≤ 1 / 4 → P.aStar = aStar → P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
      ∀ (R : SignedPerm (Fin 4)) (K' : ℕ), 1 ≤ K' → K' ≤ 100 * (S.L * S.M * S.R (P.oldOrder n + 1)) →
      (∀ i (hi : i ≤ S.k), P.oldOrder n ≤ i → i ≤ n →
        SidesLE K' ((S.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum i)).site)) →
      ∀ W : Data G S.toScales,
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 P.depth W) (4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n) →
      ℓ.IsBoxTested P X 𝔫 (W n) → ℓ.IsBoxDefinedAt P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (W n) →
      hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (W n)) W = 0 →
      ∀ U : GField G S.size,
      (∀ p : Site S.size × Fin 4 × Fin 4, (∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∈ ℓ.boxNbhd P.toOperationParams X (3 * S.L ^ n) ∧ x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n)) →
        (plaqDev U p : ℝ) ≤ 2 * K.B₃ * (4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n) * (S.spacing 0 / S.spacing (P.oldOrder n)) ^ 2) →
      (∀ i (hi : i ≤ S.k), 1 ≤ i → ∀ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, (S.cells i hi).centre b.2 ∈ ℓ.boxNbhd P.toOperationParams X (3 * S.L ^ n) → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.boxNbhd P.toOperationParams X (3 * S.L ^ n) →
        fieldAverage S.toScales 𝔫.cubeTest.hr i hi U b.1 b.2 = W i b.1 b.2) →
      ∀ η : ℝ, 0 ≤ η → (hX.stageMinimiser hL 𝔫 P.depth W).action ≤
        regionAction (fun _ ↦ 1) (plaquettesIn ((S.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (S.pi n ℓ.ord_le).unionSites X)) U.toConfig +
          regionAction (fun _ ↦ 1) ((plaquettesIn (ℓ.componentSupport X)).filter fun p ↦ p.1 ∈ ℓ.nearSites X P.toOperationParams) ((hX.stageMinimiser hL 𝔫 P.depth W).extend 1).toConfig + η →
      c₀ * P.δ' n ^ 2 / K' ^ 4 ≤
        regionAction (fun _ ↦ 1) (plaquettesIn ((S.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (S.pi n ℓ.ord_le).unionSites X)) U.toConfig + η := by
  obtain ⟨af, δf, Cf, cf, haf, hδf, hCf, hcf, Hf⟩ := hS.exists_sq_norm_box_le_action hL28 hK hMc hc hb hQ hsum hcb hδb hCb hbond
  obtain ⟨cg, Cg, hcg, hCg, Hg⟩ := exists_dev_boxGaugedData_le_action (N := N) hr hG L (by omega)
  obtain ⟨cz, C₂₄, hcz, hC₂₄, Hbox⟩ := hS.exists_isBoxAt hL28 hK hMc hc hb
  have hB₃ := K.B₃_pos
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  have ha₁ := K.a₁v_pos
  have hrpos := hr.pos
  refine ⟨af, (8 * Cg + 2 * Cf + 1)⁻¹, haf, by positivity, fun aStar ha haa a M hp₀ hp₁ hq₁ => ?_⟩
  obtain ⟨c₁, cX, hc₁, hcX, Hf⟩ := Hf aStar ha haa
  obtain ⟨Cd, hCd⟩ : ∃ x, x = Cg * (2 * K.B₃ + 5 * K.B₃ * B₈) := ⟨_, rfl⟩
  have hCd0 : 0 < Cd := by rw [hCd]; positivity
  obtain ⟨θ, hθ, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, q₁₀, q₁₁, q₁₂, q₁₃, q₁₄⟩ : ∃ θ > (0 : ℝ), (5 * K.B₃ * B₈) * θ ≤ cg ∧ 2 * K.B₃ * θ ≤ cg ∧ (4 * Cd) * θ ≤ min r (min (cX / 2) 1) ∧
      (1 + 4 * Cd + 20 * C₂₄) * θ ≤ aStar ∧ 6 * θ ≤ cX ∧ (4 * Cg * (2 * K.B₃) ^ 4) * θ ≤ 1 / 8 ∧ (100 * Cg * K.B₃ ^ 2 * B₈ ^ 2) * θ ≤ 1 / 8 ∧ (16 * Cf * Cd / aStar) * θ ≤ 1 / 20 ∧ (35 * Cf) * θ ≤ 1 / 20 ∧
      (20 * Cf) * θ ≤ 1 / 20 ∧ Cf * θ ≤ 1 / 20 ∧ (144 * Cf) * θ ≤ 1 / 20 ∧ 1 * θ ≤ K.a₁v ∧ 1 * θ ≤ 1 := by
    have h8 : (0 : ℝ) < 1 / 8 := by norm_num
    have h20 : (0 : ℝ) < 1 / 20 := by norm_num
    obtain ⟨x, h₀, h⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and ((eventually_mul_le_nhdsGT (5 * K.B₃ * B₈) hcg).and ((eventually_mul_le_nhdsGT (2 * K.B₃) hcg).and
      ((eventually_mul_le_nhdsGT (4 * Cd) (by positivity : 0 < min r (min (cX / 2) 1))).and ((eventually_mul_le_nhdsGT (1 + 4 * Cd + 20 * C₂₄) ha).and ((eventually_mul_le_nhdsGT 6 hcX).and
      ((eventually_mul_le_nhdsGT (4 * Cg * (2 * K.B₃) ^ 4) h8).and ((eventually_mul_le_nhdsGT (100 * Cg * K.B₃ ^ 2 * B₈ ^ 2) h8).and ((eventually_mul_le_nhdsGT (16 * Cf * Cd / aStar) h20).and
      ((eventually_mul_le_nhdsGT (35 * Cf) h20).and ((eventually_mul_le_nhdsGT (20 * Cf) h20).and ((eventually_mul_le_nhdsGT Cf h20).and ((eventually_mul_le_nhdsGT (144 * Cf) h20).and
      ((eventually_mul_le_nhdsGT 1 ha₁).and (eventually_mul_le_nhdsGT 1 one_pos))))))))))))))).exists
    exact ⟨x, h₀, h⟩
  obtain ⟨γ₁, hγ₁, G₁⟩ := a.exists_isBoxSmall_and_mul_le L M (c := min cz (c₁ / 5)) (by positivity) (5 * C₂₄ * (M : ℝ) ^ 7) hcz
  obtain ⟨γ₂, hγ₂, G₂⟩ := a.exists_labelDataSize_le (L := L) (by omega) M hδf (c := cX / 2) (by positivity) aStar 5
  obtain ⟨γ₃, hγ₃, G₃⟩ := a.exists_boxTestNumbers hp₀ hp₁ hq₁ (L := L) (by omega) M 20 hcf hθ
  obtain ⟨γ₄, hγ₄, G₄⟩ := (Filter.Eventually.and eventually_mem_nhdsWithin (a.eventually_forall_log_ref (Filter.eventually_ge_atTop 107))).exists
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄), ?_⟩
  rintro S ĝ hadm rfl hγ hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hκ rfl hN hδ' R K' hK' hK'le hsides W hreg hbox hdef htest U hU havg η hη hact
  obtain ⟨⟨hg₁, hg₂⟩, hg₃, hg₄⟩ := by simpa only [le_min_iff] using hγ
  have hSL := h𝔫.L_eq
  have hn := ℓ.ord_le
  have hεn := S.ε_pos n hn
  have ht := hadm.ref_pos hn
  obtain ⟨hsm, hϑ⟩ := G₁ hadm hSL rfl hg₁ n hn
  obtain ⟨-, hsize⟩ := G₂ hadm hSL rfl hg₂ P rfl n hn hX.oldOrder_lt hN hδ'
  obtain ⟨Y, hY1, hYm, y₁, y₂, y₃, y₄, y₅, -, y₇, y₈, y₉⟩ := G₃ hadm hSL rfl hg₃ P n hn hX.oldOrder_lt hN (hδ' n le_rfl)
  have hR107 : 107 ≤ S.R n := by
    have h1 := G₄ hadm hg₄ n hn
    have h2 := Real.rpow_le_rpow_of_exponent_le (by linarith only [h1] : (1 : ℝ) ≤ Real.log (ĝ n ^ (-2 : ℤ))) (one_le_two.trans a.two_le_r)
    rw [Real.rpow_one] at h2
    exact_mod_cast h1.trans (h2.trans (hadm.log_rpow_le_R hn))
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  have hhn := hX.oldOrder_add_one_lt
  set t := ĝ n with ht'
  set δ₀ := P.δ' n with hδ₀
  have hδ0 : 0 < δ₀ := P.δ'_pos n
  have hY0 : 0 ≤ Y := zero_le_one.trans hY1
  have hT : ∀ {c' b' : ℝ} {j : ℕ}, 0 ≤ c' → j ≤ 20 → c' * θ ≤ b' → c' * (Y ^ j * t) ≤ b' := fun hc' hj h =>
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY1 hj) ht.le).trans ((mul_comm _ _).trans_le hYm)) hc').trans h
  have hYt : ∀ {i j : ℕ}, i ≤ j → Y ^ i * t ≤ Y ^ j * t := fun h => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY1 h) ht.le
  have ht1 : t ≤ 1 := by
    have := hT (c' := 1) (j := 0) zero_le_one (by norm_num) q₁₄
    linarith only [this]
  -- the numbers of the data
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hM1 : (1 : ℝ) ≤ S.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos S.L_pos _).ne')
  obtain ⟨u, hu⟩ : ∃ x, x = (S.M : ℝ) ^ 7 * S.ε n := ⟨_, rfl⟩
  rw [← hu] at y₄ y₉
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu6 : (S.M : ℝ) ^ 6 * S.ε n ≤ u := hu ▸ mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 (by norm_num)) hεn.le
  obtain ⟨β, hβ⟩ : ∃ x, x = 2 * K.B₃ * (4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n) := ⟨_, rfl⟩
  have hreg0 : 0 ≤ 4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n := by
    have h1 : 0 ≤ a.cascadeThreshold S.L ĝ n := by
      rw [AdmissibleConstants.cascadeThreshold, AdmissibleConstants.cascadeFactor, AdmissibleConstants.cascadeCoeff, cascadeCoeff, couplingThreshold]
      have h2 : 0 ≤ Real.log (ĝ n ^ (-2 : ℤ)) := (by norm_num : (0 : ℝ) ≤ 107).trans (G₄ hadm hg₄ n hn)
      have := a.A₀_pos
      positivity
    positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  obtain ⟨α, hα⟩ : ∃ x, x = 5 * K.B₃ * B₈ * (S.M : ℝ) ^ 6 * S.ε n := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hαu : α ≤ 5 * K.B₃ * B₈ * u := by
    have := mul_le_mul_of_nonneg_left hu6 (by positivity : 0 ≤ 5 * K.B₃ * B₈)
    rw [hα]; linarith only [this]
  have hαY : α ≤ 5 * K.B₃ * B₈ * (Y ^ 1 * t) := by
    rw [pow_one]; exact hαu.trans (mul_le_mul_of_nonneg_left y₄ (by positivity))
  have hLN2 : (S.L : ℝ) ^ (2 * P.depth) ≤ Y ^ 2 := by
    rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) y₃ 2
  have hLβ : (S.L : ℝ) ^ (2 * P.depth) * β ≤ 2 * K.B₃ * (Y ^ 3 * t) := by
    rw [hβ] at hβ0 ⊢
    refine (mul_le_mul hLN2 (mul_le_mul_of_nonneg_left y₅ (by positivity)) hβ0 (by positivity)).trans_eq ?_
    ring
  have hLβ0 : 0 ≤ (S.L : ℝ) ^ (2 * P.depth) * β := by positivity
  have hK'1 : (1 : ℝ) ≤ K' := by exact_mod_cast hK'
  have hK'0 : (K' : ℝ) ≤ 100 * (S.L * S.M * S.R (P.oldOrder n + 1)) := by exact_mod_cast hK'le
  have hK'Y : (K' : ℝ) ≤ Y := hK'0.trans y₁
  have hK'4 : (K' : ℝ) ^ 4 ≤ Y ^ 4 := pow_le_pow_left₀ (by positivity) hK'Y 4
  -- the box at the field
  obtain ⟨tr, htr⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  have hden : ℓ.DenominatorHyp K hr hG eMc a (ĝ S.k) S ĝ 𝔫 P X (W n) :=
    { hbox with
      isAdmissible := hadm
      ref_le := le_rfl
      κs_le := hκ
      minimiserSetting := h𝔫
      κs_eq := hnum.κs_eq
      g_eq := hnum.g_eq n le_rfl
      ε_eq := hnum.ε_eq n le_rfl
      isSmallOld := hX }
  obtain ⟨Ve, hVe, hz⟩ := Hbox hden hL htr.symm (hsm.mono (min_le_left _ _)) hϑ
  specialize hz R
  set W₀ := ℓ.boxReferenceData P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (W n) with hW₀
  set F := ℓ.boxGaugedData P.toOperationParams X R W₀ W with hF
  set B' := ℓ.boxFluctuation P.toOperationParams X R W₀ W with hB'
  have hG' := Hg S.toCubeSystem hL 𝔫 h𝔫 n ℓ P X hX R K' hK' hsides _ W hdef U α β hα0 hβ0 (hαY.trans (hT (by positivity) (by norm_num) q₁)) (hLβ.trans (hT (by positivity) (by norm_num) q₂)) (hβ ▸ hU)
    (hα ▸ hz.boxBackgroundProperty.mem_regularFields R.perm fun μ ↦ decide (R.sign μ = 1)) havg
  -- the size of the field
  obtain ⟨d₀, hd₀⟩ : ∃ x, x = Cd * (Y ^ 6 * t) := ⟨_, rfl⟩
  have hd₀0 : 0 ≤ d₀ := by rw [hd₀]; positivity
  have hd4 : 4 * d₀ ≤ min 𝔫.cubeTest.r (min (cX / 2) 1) := by
    have := hT (c' := 4 * Cd) (j := 6) (by positivity) (by norm_num) q₃
    rw [hd₀]; linarith only [this]
  obtain ⟨hdr, hdX, hd1⟩ : 4 * d₀ ≤ 𝔫.cubeTest.r ∧ 4 * d₀ ≤ cX / 2 ∧ 4 * d₀ ≤ 1 := by simpa only [le_min_iff] using hd4
  have hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ hX.boxBonds hL i hi, dev (F i b.1 b.2 * (W₀ i b.1 b.2)⁻¹) ≤ d₀ := fun i hi b hb => by
    refine (hG' i hi b hb).1.trans ?_
    have h1 : (S.L : ℝ) ^ (2 * P.depth) * β + α ≤ (2 * K.B₃ + 5 * K.B₃ * B₈) * (Y ^ 3 * t) := by
      have h2 := mul_le_mul_of_nonneg_left (hYt (show 1 ≤ 3 by norm_num)) (by positivity : 0 ≤ 5 * K.B₃ * B₈)
      linarith only [hLβ, hαY, h2]
    have h3 : (K' : ℝ) ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ (by positivity) hK'Y 3
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h3 hCg.le) h1 (by positivity) (by positivity)).trans_eq ?_
    rw [hd₀, hCd]; ring
  have hbd : ∀ i (hi : i ≤ S.k), ∀ b ∈ hX.boxBonds hL i hi, ∀ {v : ℝ}, dev (F i b.1 b.2 * (W₀ i b.1 b.2)⁻¹) ≤ v → bondDeviation (F i) (W₀ i) b ≤ ENNReal.ofReal v := fun i hi b hb v hv =>
    (bondDeviation_le_ofReal_iff ((norm_nonneg _).trans hv)).2 hv
  have hlog : ∀ i (hi : i ≤ S.k), ∀ b ∈ hX.boxBonds hL i hi, ‖B' i b‖ ≤ 2 * dev (F i b.1 b.2 * (W₀ i b.1 b.2)⁻¹) := fun i hi b hb => by
    have h1 := hdev i hi b hb
    have h0 : 0 ≤ dev (F i b.1 b.2 * (W₀ i b.1 b.2)⁻¹) := norm_nonneg _
    exact norm_bondLog_le_of_bondDeviation_le (by positivity) (by linarith only [h1, hd1, hd₀0]) (hbd i hi b hb (by linarith only))
  -- the largest value of the field
  have hfail := (hX.boxFluctuationTest_eq_zero_iff hL).1 htest
  push Not at hfail
  obtain ⟨i₁, hi₁, b₁, hb₁, hfail⟩ := hfail
  obtain ⟨⟨i₀, b₀⟩, ⟨hi₀, hb₀⟩, hmax⟩ : ∃ c : (i : ℕ) × (Fin 4 × Site (S.cellNum i)), (∃ hi, c.2 ∈ hX.boxBonds hL c.1 hi) ∧ ∀ i (hi : i ≤ S.k), ∀ b ∈ hX.boxBonds hL i hi, ‖B' i b‖ ≤ ‖B' c.1 c.2‖ := by
    have hfin : Set.Finite {c : (i : ℕ) × (Fin 4 × Site (S.cellNum i)) | ∃ hi, c.2 ∈ hX.boxBonds hL c.1 hi} :=
      ((Finset.range (S.k + 1)).sigma fun i => (univ : Finset (Fin 4 × Site (S.cellNum i)))).finite_toSet.subset fun c ⟨hi, _⟩ => mem_coe.2 (mem_sigma.2 ⟨mem_range.2 (Nat.lt_succ_of_le hi), mem_univ _⟩)
    obtain ⟨c, hc, h⟩ := Set.exists_max_image _ (fun c : (i : ℕ) × (Fin 4 × Site (S.cellNum i)) => ‖B' c.1 c.2‖) hfin ⟨⟨i₁, b₁⟩, hi₁, hb₁⟩
    exact ⟨c, hc, fun i hi b hb => h ⟨i, b⟩ ⟨hi, hb⟩⟩
  simp only at hi₀ hb₀ hmax
  obtain ⟨D, hD⟩ : ∃ x, x = ‖B' i₀ b₀‖ := ⟨_, rfl⟩
  rw [← hD] at hmax
  have hδD : δ₀ ≤ D := by
    refine le_trans (not_lt.1 fun h => hfail ⟨?_, h⟩) (hmax i₁ hi₁ b₁ hb₁)
    refine (hbd i₁ hi₁ b₁ hb₁ (hdev i₁ hi₁ b₁ hb₁)).trans_lt ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith only [hd1, hd₀0])
  have hD0 : 0 < D := hδ0.trans_le hδD
  have hDd : D ≤ 2 * d₀ := hD.trans_le <| (hlog i₀ hi₀ b₀ hb₀).trans (mul_le_mul_of_nonneg_left (hdev i₀ hi₀ b₀ hb₀) zero_le_two)
  have hD2 : δ₀ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hδ0.le hδD 2
  obtain ⟨Au, hAu⟩ : ∃ x, x = regionAction (fun _ ↦ 1) (plaquettesIn ((S.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (S.pi n ℓ.ord_le).unionSites X)) U.toConfig := ⟨_, rfl⟩
  rw [← hAu] at hact ⊢
  have hAu0 : 0 ≤ Au := hAu ▸ regionAction_nonneg (fun _ _ ↦ zero_le_one) (GField.isGField_toConfig U).gauge
  have ht2 : t ^ 2 ≤ Y ^ 2 * δ₀ ^ 2 := (pow_le_pow_left₀ ht.le y₇ 2).trans_eq (mul_pow _ _ _)
  obtain ⟨v, hv⟩ : ∃ x, x = (S.L : ℝ)⁻¹ ^ (2 * P.depth) := ⟨_, rfl⟩
  rw [← hv] at y₉
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hv1 : v ≤ 1 := hv ▸ pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL1)
  obtain ⟨V, hV⟩ : ∃ x, x = (S.L * S.M * S.R (P.oldOrder n + 1) : ℝ) ^ 4 * P.depth := ⟨_, rfl⟩
  rw [← hV] at y₂ y₉
  have hV1 : 1 ≤ V := by
    rw [hV]
    have h1 : (1 : ℝ) ≤ S.L * S.M * S.R (P.oldOrder n + 1) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos S.L_pos (pow_pos S.L_pos _)) (pow_pos S.L_pos _)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (by exact_mod_cast P.one_le_depth)
  -- the term with `L^{-2N}`
  have hspec : (K' : ℝ) ^ 4 * V * (u * δ₀ + u ^ 2) * v ≤ θ * δ₀ ^ 2 := by
    refine le_trans ?_ y₉
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK'0 4) (by positivity)) (by positivity)) hv0
  suffices hfin : D ^ 2 ≤ (8 * Cg + 2 * Cf) * K' ^ 4 * (Au + η) by
    have hAη : 0 ≤ Au + η := by
      by_contra h
      have h1 : (8 * Cg + 2 * Cf) * K' ^ 4 * (Au + η) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.1 h).le
      have h2 : 0 < D ^ 2 := by positivity
      linarith only [hfin, h1, h2]
    rw [div_le_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    have h1 : 0 ≤ (K' : ℝ) ^ 4 * (Au + η) := by positivity
    linarith only [hfin, h1, hD2]
  obtain ⟨hih, ho₁, ho₂⟩ | ⟨hih, hn₁, hn₂⟩ := hX.boxBonds_outer_or_inner hL hb₀
  swap
  · -- the inner bonds
    have h1 := (hG' i₀ hi₀ b₀ hb₀).2 hih hn₁ hn₂
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hlog i₀ hi₀ b₀ hb₀) 2
    rw [← hD] at h2
    rw [← hAu, ← hv] at h1
    generalize dev (F i₀ b₀.1 b₀.2 * (W₀ i₀ b₀.1 b₀.2)⁻¹) = w at h1 h2
    have e₁ : 4 * Cg * K' ^ 4 * ((S.L : ℝ) ^ (2 * P.depth) * β) ^ 4 ≤ 1 / 8 * D ^ 2 := by
      have f₁ := pow_le_pow_left₀ hLβ0 hLβ 4
      have f₂ : t ^ 4 ≤ t * (Y ^ 2 * δ₀ ^ 2) := by
        have f₃ : t ^ 2 * t ^ 2 ≤ t * (Y ^ 2 * δ₀ ^ 2) := mul_le_mul ((pow_two t).trans_le (mul_le_of_le_one_left ht.le ht1)) ht2 (by positivity) ht.le
        linarith only [f₃]
      have f₄ := hT (c' := 4 * Cg * (2 * K.B₃) ^ 4) (j := 18) (by positivity) (by norm_num) q₆
      calc _ ≤ 4 * Cg * Y ^ 4 * (2 * K.B₃ * (Y ^ 3 * t)) ^ 4 := mul_le_mul (mul_le_mul_of_nonneg_left hK'4 (by positivity)) f₁ (by positivity) (by positivity)
        _ = 4 * Cg * (2 * K.B₃) ^ 4 * Y ^ 16 * t ^ 4 := by ring
        _ ≤ 4 * Cg * (2 * K.B₃) ^ 4 * Y ^ 16 * (t * (Y ^ 2 * δ₀ ^ 2)) := mul_le_mul_of_nonneg_left f₂ (by positivity)
        _ = 4 * Cg * (2 * K.B₃) ^ 4 * (Y ^ 18 * t) * δ₀ ^ 2 := by ring
        _ ≤ 1 / 8 * D ^ 2 := mul_le_mul f₄ hD2 (by positivity) (by norm_num)
    have e₂ : 4 * Cg * K' ^ 4 * (α * v) ^ 2 ≤ 1 / 8 * D ^ 2 := by
      have f₁ : (α * v) ^ 2 ≤ (5 * K.B₃ * B₈ * u) ^ 2 * v := by
        rw [mul_pow]
        exact mul_le_mul (pow_le_pow_left₀ hα0 hαu 2) (pow_le_of_le_one hv0 hv1 two_ne_zero) (by positivity) (by positivity)
      have f₂ : (K' : ℝ) ^ 4 * u ^ 2 * v ≤ θ * δ₀ ^ 2 := by
        refine le_trans ?_ hspec
        have g₁ : (K' : ℝ) ^ 4 * u ^ 2 * v * 1 ≤ (K' : ℝ) ^ 4 * u ^ 2 * v * V := mul_le_mul_of_nonneg_left hV1 (by positivity)
        have g₂ : 0 ≤ (K' : ℝ) ^ 4 * V * (u * δ₀) * v := by positivity
        linarith only [g₁, g₂]
      calc _ ≤ 4 * Cg * K' ^ 4 * ((5 * K.B₃ * B₈ * u) ^ 2 * v) := mul_le_mul_of_nonneg_left f₁ (by positivity)
        _ = 100 * Cg * K.B₃ ^ 2 * B₈ ^ 2 * (K' ^ 4 * u ^ 2 * v) := by ring
        _ ≤ 100 * Cg * K.B₃ ^ 2 * B₈ ^ 2 * (θ * δ₀ ^ 2) := mul_le_mul_of_nonneg_left f₂ (by positivity)
        _ = 100 * Cg * K.B₃ ^ 2 * B₈ ^ 2 * θ * δ₀ ^ 2 := by ring
        _ ≤ 1 / 8 * D ^ 2 := mul_le_mul q₇ hD2 (by positivity) (by norm_num)
    have e₃ : 0 ≤ 2 * Cf * K' ^ 4 * (Au + η) := by positivity
    have e₄ : 0 ≤ 8 * Cg * K' ^ 4 * η := by positivity
    have e₅ : 0 ≤ Cg * K' ^ 4 * Au := by positivity
    linarith only [h1, h2, e₁, e₂, e₃, e₄, e₅, sq_nonneg D]
  -- the outer bonds: the data near the old region
  have hstage : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 P.depth F) (4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n) :=
    (hX.isRegularData_stageLocalData_boxGaugedData_iff hL W₀ W 𝔫.two_mul_L_le_mul_pow_eMc P.depth _).2 hreg
  obtain ⟨ϑ, hϑ'⟩ : ∃ x, x = 5 * C₂₄ * (S.M : ℝ) ^ 7 * S.ε n := ⟨_, rfl⟩
  have hϑ0 : 0 ≤ ϑ := by rw [hϑ']; have := zero_lt_one.trans_le hC₂₄; positivity
  have hhalf : IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) (ℓ.boxHalfData P X F) P.aStar := by
    refine (hX.isRegularData_boxHalfData_of_norm_le hL 𝔫 (t := d₀ + ϑ) hreg0 (by positivity) hstage fun hh b hb hbQ => ?_).mono ?_
    · obtain ⟨g₁, g₂⟩ := Scales.mem_bondsWithin.1 hb
      have g₃ := not_or.1 (mt Scales.mem_bondsMeeting.2 hbQ)
      have hbB := (hX.mem_layerBonds_and_mem_boxBonds_of_mem_bondsWithin_sdiff hL 𝔫 (hh := hh) (Scales.mem_bondsWithin.2
        ⟨mem_sdiff.2 ⟨Label.oldNbhd_mono (by norm_num) g₁, g₃.1⟩, mem_sdiff.2 ⟨Label.oldNbhd_mono (by norm_num) g₂, g₃.2⟩⟩)).2
      have e₁ := (bondDeviation_le_ofReal_iff_norm_sub_le hd₀0).1 (hbd _ hh b hbB (hdev _ hh b hbB))
      have e₂ := hz.boxPairProperty_outer.norm_reference_sub_one_le_of_lt _ hh (by omega) b hbB
      have e₃ := hz.boxPairReferenceAt_eq hX hdef (.inr hbB)
      rw [show 𝔫.cubeTest.boxPairReference 𝔫.𝔱 n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) (c₉ * (S.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R) _ _ (P.oldOrder n) b.1 b.2 = _ from e₃] at e₂
      have e₄ : S.spacing (P.oldOrder n) / S.spacing n ≤ 1 := by
        rw [CubeSystem.spacing_div_spacing_eq_inv_pow S.toCubeSystem (by omega : P.oldOrder n ≤ n)]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
      refine (bondDeviation_le_ofReal_iff_norm_sub_le (by positivity)).2 ?_
      refine (norm_sub_le_norm_sub_add_norm_sub _ (((W₀ (P.oldOrder n) b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) _).trans (add_le_add e₁ ?_)
      rw [← hϑ'] at e₂
      exact e₂.trans (mul_le_of_le_one_right hϑ0 e₄)
    · have e₁ : ϑ ≤ 5 * C₂₄ * (Y ^ 6 * t) := by
        have f₁ : u ≤ Y ^ 6 * t := y₄.trans ((congrArg (· * t) (pow_one Y).symm).trans_le (hYt (by norm_num)))
        have f₂ := mul_le_mul_of_nonneg_left f₁ (by linarith only [hC₂₄] : 0 ≤ 5 * C₂₄)
        rw [hϑ']; rw [hu] at f₂; linarith only [f₂]
      have e₂ : 4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n ≤ Y ^ 6 * t := y₅.trans ((congrArg (· * t) (pow_one Y).symm).trans_le (hYt (by norm_num)))
      have e₃ := hT (c' := 1 + 4 * Cd + 20 * C₂₄) (j := 6) (by linarith only [hC₂₄, hCd0]) (by norm_num) q₄
      rw [hd₀]
      linarith only [e₁, e₂, e₃]
  -- the operation with the threshold `2D`
  let P₂ : ROperationParams := { P with
    δ' := Function.update P.δ' n (2 * D)
    δ'_pos := fun j => by
      rcases eq_or_ne j n with rfl | hj
      · rw [Function.update_self]; positivity
      · rw [Function.update_of_ne hj]; exact P.δ'_pos j }
  have hP₂ : P₂.δ' n = 2 * D := Function.update_self _ _ _
  have hX₂ : ℓ.IsSmallOld P₂.toOperationParams X := hX
  have h2D : 2 * D ≤ 4 * d₀ := by linarith only [hDd]
  have htest₂ : hX₂.boxFluctuationTest hL R W₀ W = 1 := (hX₂.boxFluctuationTest_eq_one_iff hL).2 fun i hi b hb => by
    refine ⟨(hbd i hi b hb (hdev i hi b hb)).trans_lt ?_, ?_⟩
    · rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith only [hd1, hd₀0])
    · rw [hP₂]
      exact (hmax i hi b hb).trans_lt (by linarith only [hD0])
  have hreal : hX₂.IsRealFields hL 𝔫 (5 * S.ε n) Ve F B' (fun _ _ ↦ 0) :=
    { plaqSmallOn := hVe
      box := fun i hi b hb => (hX₂.boxFluctuation_mem_lie_and_norm_lt hL 𝔫.cubeTest.hr (hP₂.trans_le (h2D.trans hdr)) htest₂ hi hb).imp_right le_of_lt
      norm_coord_le := (hX₂.isRealFields_one_one hL 𝔫 le_rfl).norm_coord_le
      isRegularData := hhalf }
  have hsize₂ : Label.labelDataSize S.toCubeSystem P₂ n δf (5 * S.ε n) ≤ cX := by
    have e₁ : ∑ j ∈ Finset.Ico (P.oldOrder n) n, P₂.δ' j = ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j := sum_congr rfl fun j hj => Function.update_of_ne (mem_Ico.1 hj).2.ne _ _
    have e₂ : Label.labelDataSize S.toCubeSystem P₂ n δf (5 * S.ε n) = (S.M : ℝ) ^ 7 * (5 * S.ε n) + 2 * D + P.aStar * Real.exp (-(δf * (S.L * S.M * S.R (P.oldOrder n + 1)))) +
        ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j := by
      rw [Label.labelDataSize, hP₂, ← e₁]
    rw [Label.labelDataSize] at hsize
    rw [e₂]
    linarith only [hsize, h2D, hdX, hδ0]
  obtain ⟨E, hE⟩ : ∃ x, x = Real.exp (-(cf * (S.M * S.R n))) := ⟨_, rfl⟩
  rw [← hE] at y₈
  have hE0 : 0 ≤ E := hE ▸ (Real.exp_pos _).le
  have hEt : E ≤ t := y₈.trans (pow_le_of_le_one ht.le ht1 (by norm_num))
  obtain ⟨Q₁, hQ₁⟩ : ∃ x, x = (S.L : ℝ) ^ P.depth * ((S.M : ℝ) ^ 7 * (5 * S.ε n) + E) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q₁ := by rw [hQ₁]; positivity
  have hQ1 : Q₁ ≤ 6 * (Y ^ 2 * t) := by
    rw [hQ₁]
    have e₁ : (S.M : ℝ) ^ 7 * (5 * S.ε n) + E ≤ 6 * (Y * t) := by
      have f₁ : t ≤ Y * t := le_mul_of_one_le_left ht.le hY1
      have f₂ : (S.M : ℝ) ^ 7 * (5 * S.ε n) = 5 * u := by rw [hu]; ring
      rw [f₂]; linarith only [y₄, hEt, f₁]
    refine (mul_le_mul y₃ e₁ (by positivity) hY0).trans_eq ?_
    ring
  obtain ⟨W₂, hW₂, hf⟩ := Hf S.toCubeSystem hL 𝔫 h𝔫 h𝔱 n ℓ P₂ X hX₂ rfl hR107 (by rw [hnum.g_eq n le_rfl]; exact ht.trans_le (hadm.ref_le_coupling n hn)) (5 * S.ε n) (by positivity)
    (by linarith only [(hsm.mono (min_le_right _ _)).pow_sixteen_mul_ε_le]) (by linarith only [(hsm.mono (min_le_right _ _)).pow_five_mul_R_mul_ε_le]) hsize₂
    (by rw [← hE]; exact hQ₁ ▸ hQ1.trans (hT (by norm_num) (by norm_num) q₅)) R Ve F B' _ hreal K' hK' hsides fun i hi b hb => by
      have e₁ : F i b.1 b.2 = W₀ i b.1 b.2 := (hX.isBoxTreeGauge_boxTreeGauge hL R W₀ W).2 i hi b hb
      have e₂ : bondDeviation (F i) (W₀ i) b ≤ ENNReal.ofReal (0 / 2) := by
        rw [bondDeviation, e₁]
        exact (bondDeviation_self (W₀ i) b).trans_le zero_le
      exact norm_le_zero_iff.1 (norm_bondLog_le_of_bondDeviation_le le_rfl zero_le_one e₂)
  have hf := hf i₀ hi₀ b₀ hb₀ hih ho₁ ho₂
  -- the configuration of the last stage
  have hout : ∀ b ∈ S.outerBonds n hn ((S.pi n hn).unionSites X) (ℓ.treatedBox P.toOperationParams X), Ve b.1 b.2 = W n b.1 b.2 := fun b hb ↦ hz.outer_eq hb
  have hV₀ : ∀ i (hi : i ≤ S.k), ∀ b ∈ hX.boxBonds hL i hi, ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ (5 * S.ε n) Ve)
      Ve.toConfig i b.1 b.2 = W₀ i b.1 b.2 := fun i hi b hb ↦ hz.boxPairReferenceAt_eq hX hdef (.inr hb)
  have e₁ : W₂ = hX.supportStageData hL 𝔫 P.depth F := Data.toComplex_injective (hW₂.trans (hX₂.lastStageData_boxFluctuation_eq_toComplex hL htest₂ hout hV₀))
  have hmin : hX.realLabelConfig hL 𝔫 W₂ (fun _ _ ↦ 0) P.depth = hX.stageMinimiser hL 𝔫 P.depth F :=
    e₁ ▸ (hX.realLabelConfig_depth hL 𝔫 _ _).trans (Label.IsSmallOld.localMinimiser_congr hX hL 𝔫 (hX.supportStageData_eqOnLayers hL 𝔫 _ F))
  have hsr : hX.IsStageRegular hL 𝔫 P.depth W := by
    refine hreg.mono (y₅.trans ?_)
    rw [h𝔫.a₁v_eq]
    have := hT (c' := 1) (j := 1) zero_le_one (by norm_num) q₁₃
    linarith only [this]
  obtain ⟨Aζ, hAζ⟩ : ∃ x, x = (plaquetteActionOn ((S.pi n ℓ.ord_le).unionSites X) (ℓ.boxShellActionWeight P.toOperationParams X) ((hX.realLabelConfig hL 𝔫 W₂ (fun _ _ ↦ 0) P.depth).extend 1).toConfig).re := ⟨_, rfl⟩
  have hAle : Aζ ≤ Au + η := by
    rw [hAζ, hmin, hX.plaquetteActionOn_boxShellActionWeight_eq, hX.plaquetteActionOn_stageMinimiser_boxGaugedData (h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth).toMinimiserUniquenessHyp hsr,
      re_plaquetteActionOn_eq_sum]
    rw [SupportField.action_eq_regionAction _ 1, regionAction_eq_sum _ fun p hp ↦ (mem_plaquettesIn.1 hp).1,
      regionAction_eq_sum (fun _ ↦ 1) (Q := (plaquettesIn (ℓ.componentSupport X)).filter fun p ↦ p.1 ∈ ℓ.nearSites X P.toOperationParams) fun p hp ↦ (mem_plaquettesIn.1 (mem_filter.1 hp).1).1,
      ← sum_filter_add_sum_filter_not _ (fun p ↦ p.1 ∈ ℓ.nearSites X P.toOperationParams)] at hact
    rw [← sum_filter_add_sum_filter_not _ (fun p ↦ p.1 ∈ ℓ.nearSites X P.toOperationParams)]
    have f₁ : ∑ p ∈ (plaquettesIn (ℓ.componentSupport X)).filter fun p ↦ p.1 ∈ ℓ.nearSites X P.toOperationParams,
        ℓ.boxShellActionWeight P.toOperationParams X p * ((plaqDev ((hX.stageMinimiser hL 𝔫 P.depth W).extend 1) p : ℝ) ^ 2 / 2) = 0 := sum_eq_zero fun p hp => by
      obtain ⟨g₁, g₂⟩ := mem_filter.1 hp
      rw [hX.boxShellActionWeight_eq_zero_of_mem_nearSites (mem_plaquettesIn.1 g₁).1.ne g₂, zero_mul]
    have f₂ : ∑ p ∈ (plaquettesIn (ℓ.componentSupport X)).filter fun p ↦ ¬ p.1 ∈ ℓ.nearSites X P.toOperationParams,
        ℓ.boxShellActionWeight P.toOperationParams X p * ((plaqDev ((hX.stageMinimiser hL 𝔫 P.depth W).extend 1) p : ℝ) ^ 2 / 2) ≤
        ∑ p ∈ (plaquettesIn (ℓ.componentSupport X)).filter fun p ↦ ¬ p.1 ∈ ℓ.nearSites X P.toOperationParams, 1 * ((plaqDev ((hX.stageMinimiser hL 𝔫 P.depth W).extend 1) p : ℝ) ^ 2 / 2) :=
      sum_le_sum fun p _ => mul_le_mul_of_nonneg_right Label.boxShellActionWeight_mem_Icc.2 (by positivity)
    rw [f₁]
    linarith only [hact, f₂]
  -- the errors are small against `D²`
  have hf' : D ^ 2 ≤ Cf * K' ^ 4 * (Aζ + V * ((2 * D) ^ 3 / P.aStar + (S.M : ℝ) ^ 7 * (5 * S.ε n) * (2 * D + (S.M : ℝ) ^ 7 * (5 * S.ε n)) * v + (S.M : ℝ) ^ 6 * (5 * S.ε n) * (2 * D) ^ 2 + E) +
      K' ^ 4 * (Q₁ * (2 * D)) ^ 2) := by
    rw [hP₂, hD] at hf
    rw [hD, hAζ, hV, hv, hQ₁, hE]
    exact hf
  have hD20 : 0 ≤ D ^ 2 := by positivity
  clear hf hmin e₁
  have g₁ : Cf * K' ^ 4 * (V * ((2 * D) ^ 3 / P.aStar)) ≤ 1 / 20 * D ^ 2 := by
    have f₁ := hT (c' := 16 * Cf * Cd / P.aStar) (j := 11) (by positivity) (by norm_num) q₈
    calc _ ≤ Cf * Y ^ 4 * (Y * ((2 * D) ^ 3 / P.aStar)) := mul_le_mul (mul_le_mul_of_nonneg_left hK'4 hCf) (mul_le_mul_of_nonneg_right y₂ (by positivity)) (by positivity) (by positivity)
      _ = 8 * Cf * Y ^ 5 / P.aStar * D ^ 2 * D := by field_simp; ring
      _ ≤ 8 * Cf * Y ^ 5 / P.aStar * D ^ 2 * (2 * d₀) := mul_le_mul_of_nonneg_left hDd (by positivity)
      _ = 16 * Cf * Cd / P.aStar * (Y ^ 11 * t) * D ^ 2 := by rw [hd₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right f₁ hD20
  have g₂ : Cf * K' ^ 4 * (V * ((S.M : ℝ) ^ 7 * (5 * S.ε n) * (2 * D + (S.M : ℝ) ^ 7 * (5 * S.ε n)) * v)) ≤ 1 / 20 * D ^ 2 := by
    have f₁ : (K' : ℝ) ^ 4 * V * (u * D + u ^ 2) * v ≤ θ * D ^ 2 := by
      -- the bound at `δ'_n` times `D/δ'_n ≥ 1`
      have h1 : (K' : ℝ) ^ 4 * V * (u * D + u ^ 2) * v * δ₀ ≤ (K' : ℝ) ^ 4 * V * (u * δ₀ + u ^ 2) * v * D := by
        have h2 : (u * D + u ^ 2) * δ₀ ≤ (u * δ₀ + u ^ 2) * D := by
          have := mul_le_mul_of_nonneg_left hδD (sq_nonneg u)
          linarith only [this]
        have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (K' : ℝ) ^ 4 * V * v)
        linarith only [this]
      have h3 : θ * δ₀ ^ 2 * D ≤ θ * D ^ 2 * δ₀ := by
        have := mul_le_mul_of_nonneg_left hδD (by positivity : 0 ≤ θ * δ₀ * D)
        linarith only [this]
      exact le_of_mul_le_mul_right (h1.trans ((mul_le_mul_of_nonneg_right hspec hD0.le).trans h3)) hδ0
    have f₂ : 0 ≤ (K' : ℝ) ^ 4 * V * (15 * (u * D)+ 0) * v := by positivity
    calc _ = Cf * (K' ^ 4 * V * (10 * (u * D) + 25 * u ^ 2) * v) := by rw [hu]; ring
      _ ≤ Cf * (35 * (K' ^ 4 * V * (u * D + u ^ 2) * v)) := by
        refine mul_le_mul_of_nonneg_left ?_ hCf
        have f₃ : 0 ≤ (K' : ℝ) ^ 4 * V * u ^ 2 * v := by positivity
        have f₄ : 0 ≤ (K' : ℝ) ^ 4 * V * (u * D) * v := by positivity
        linarith only [f₃, f₄]
      _ ≤ Cf * (35 * (θ * D ^ 2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f₁ (by norm_num)) hCf
      _ = 35 * Cf * θ * D ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right q₉ hD20
  have g₃ : Cf * K' ^ 4 * (V * ((S.M : ℝ) ^ 6 * (5 * S.ε n) * (2 * D) ^ 2)) ≤ 1 / 20 * D ^ 2 := by
    have f₁ := hT (c' := 20 * Cf) (j := 6) (by positivity) (by norm_num) q₁₀
    have f₂ : (S.M : ℝ) ^ 6 * (5 * S.ε n) ≤ 5 * (Y * t) := by linarith only [hu6, y₄]
    calc _ ≤ Cf * Y ^ 4 * (Y * (5 * (Y * t) * (2 * D) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK'4 hCf) (mul_le_mul y₂ (mul_le_mul_of_nonneg_right f₂ (by positivity)) (by positivity) hY0) (by positivity) (by positivity)
      _ = 20 * Cf * (Y ^ 6 * t) * D ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right f₁ hD20
  have g₄ : Cf * K' ^ 4 * (V * E) ≤ 1 / 20 * D ^ 2 := by
    have f₁ := hT (c' := Cf) (j := 7) hCf (by norm_num) q₁₁
    have f₂ : E ≤ t * (Y ^ 2 * D ^ 2) := by
      have h1 : t ^ 2 ≤ Y ^ 2 * D ^ 2 := ht2.trans (mul_le_mul_of_nonneg_left hD2 (by positivity))
      have h2 := mul_le_mul_of_nonneg_left h1 ht.le
      linarith only [y₈, h2]
    calc _ ≤ Cf * Y ^ 4 * (Y * (t * (Y ^ 2 * D ^ 2))) := mul_le_mul (mul_le_mul_of_nonneg_left hK'4 hCf) (mul_le_mul y₂ f₂ hE0 hY0) (by positivity) (by positivity)
      _ = Cf * (Y ^ 7 * t) * D ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right f₁ hD20
  have g₅ : Cf * K' ^ 4 * (K' ^ 4 * (Q₁ * (2 * D)) ^ 2) ≤ 1 / 20 * D ^ 2 := by
    have f₁ := hT (c' := 144 * Cf) (j := 12) (by positivity) (by norm_num) q₁₂
    have f₂ : (Q₁ * (2 * D)) ^ 2 ≤ (6 * (Y ^ 2 * t) * (2 * D)) ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hQ1 (by positivity)) 2
    have f₃ : t ^ 2 ≤ t := pow_le_of_le_one ht.le ht1 two_ne_zero
    calc _ ≤ Cf * Y ^ 4 * (Y ^ 4 * (6 * (Y ^ 2 * t) * (2 * D)) ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_left hK'4 hCf) (mul_le_mul hK'4 f₂ (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = 144 * Cf * Y ^ 12 * D ^ 2 * t ^ 2 := by ring
      _ ≤ 144 * Cf * Y ^ 12 * D ^ 2 * t := mul_le_mul_of_nonneg_left f₃ (by positivity)
      _ = 144 * Cf * (Y ^ 12 * t) * D ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right f₁ hD20
  have g₆ := mul_le_mul_of_nonneg_left hAle (by positivity : 0 ≤ Cf * (K' : ℝ) ^ 4)
  have g₇ : 0 ≤ 8 * Cg * K' ^ 4 * (Au + η) := by positivity
  linarith only [hf', g₁, g₂, g₃, g₄, g₅, g₆, g₇, hD20]

end CoreLean.WilsonLoop
