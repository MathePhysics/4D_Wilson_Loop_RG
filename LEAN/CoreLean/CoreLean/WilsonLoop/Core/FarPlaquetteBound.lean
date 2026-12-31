module

public import CoreLean.WilsonLoop.Core.FarPlaquetteDistance
public import CoreLean.WilsonLoop.Core.LabelMoveSize
public import CoreLean.WilsonLoop.Core.LocalisedSetting
public import CoreLean.WilsonLoop.Core.LumpedActionPair
public import CoreLean.WilsonLoop.Core.MovedPlaquetteTerm
public import CoreLean.WilsonLoop.Core.WilsonConfigurationMoves

/-!
# One plaquette of the two configurations on the polydisc — `prop:wilson-local-complex`, (B0)

Step (B0) of `prop:wilson-local-complex` compares the action of `c^{(0)}_X[e^{i𝔠}V; 0, F]` with that
of the background `U^r_0[e^{i𝔠}V]` of the box by the real slice, for one plaquette at a time.  Its
second input, besides the estimate at real `𝔠`, is a bound on the whole polydisc `‖𝔠‖_∞ ≤ r_⋄`.
Here each of the two terms of a plaquette is bounded by `(a₀/a_i)⁴`, `i` the layer of its base point
in the sequence `{Ω^Y_i}` of `eq:hole-sequence`.  The radius of the polydisc and the constant do not
depend on the order `n`, the layer `i`, the lattice or the label.  At vanishing fields `B_j` the
first configuration is, for the action, the minimiser of the last stage, so that no smaller layer
enters.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.spacing_div_pow_le_of_Ω_subset`: the factor `(a₀/a_i)⁴` in two
  sequences.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_lumpedAction_zero_eq_and_norm_le`: the lumped
  action at `(𝔠, 0)` as the action of the last stage, and the bound of its terms.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_actionTerm_pairBoxConfig_le`: the
  background of the box is defined, and the bound of its terms.

## References

* Core, `prop:wilson-local-complex` (Step B, (B0)), `lem:label-data-complex`, `prop:box-pair`,
  `cor:moved-plaquette`, `eq:hole-sequence`, `lem:last-tests-supports`(i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo _root_.CoreLean.GaugeGroup

/-- **The factor `(a₀/a_i)⁴` in two sequences of domains** (Core, `cor:label-data-orders`(i)): if
the domains of `D` lie in those of `D'`, the layer of a site in `D` is at most that in `D'`. -/
theorem DomainSeq.spacing_div_pow_le_of_Ω_subset {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT}
    {he' : e' ≤ S.mT} {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} (x : Site S.size)
    (h : ∀ i, D.Ω i ⊆ D'.Ω i) :
    (S.spacing 0 / S.spacing (D'.toDomSeq.sc x)) ^ 4 ≤
      (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 4 := by
  have h₀ := S.spacing_pos 0
  have h₁ := S.spacing_pos (D.toDomSeq.sc x)
  have h₂ := S.spacing_pos (D'.toDomSeq.sc x)
  have h₃ : S.spacing (D.toDomSeq.sc x) ≤ S.spacing (D'.toDomSeq.sc x) :=
    spacingAt_le_of_Ω_subset h x
  gcongr

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ}

/-- **The lumped action at vanishing fields, and its terms on the polydisc** (Core,
`prop:wilson-local-complex`, Step 1 and Step B, (B0); `lem:label-data-complex`): there are
`K_⋄ ≥ 1`, `c₀ > 0`, and for every `a > 0` with `2a ≤ c₀` a number `c_⋄ > 0`, chosen before the
lattice, the label and the fields, with the following property.  Let `Z` be the real centre of the
pair at vanishing fields, with the radius `ε` and the constant `2a`, `C₂₄M⁷ε ≤ c_⋄`, let
`0 < r_⋄ ≤ ε` with `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, and let `‖𝔠‖_∞ ≤ r_⋄`.  Then for every weight
the lumped action at `(𝔠, 0)` is the action of the minimiser of the last stage at the data of
`(𝔠, 0)`, and the term of each plaquette of `X ∩ W⁺` in it is at most `(a₀/a_i)⁴`, `i` the layer
of the base point in `{Ω^Y_i}`. -/
theorem HasSupportMovedMinimiser.exists_lumpedAction_zero_eq_and_norm_le
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ} (hc₁₄ : 0 < c₁₄) (hC₂₄ : 1 ≤ C₂₄)
    (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {R : SignedPerm (Fin 4)} {ε rd : ℝ}
        {V : GField G (C.cellNum n)} {F : ComplexData N C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀ ε (2 * a) V F Z → 0 < rd → rd ≤ ε →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c → labelMoveSize C P.toOperationParams Kc C₂₄ rd ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ rd →
      (∀ w, hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F w (𝔠, 0) =
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w (hX.pairMinimiser hL 𝔫 Z P.depth
          (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V (𝔠.move V) 0 F))) ∧
      ∀ {p}, p ∈ plaquettesIn (ℓ.componentSupport X) →
        ‖actionTerm (hX.pairMinimiser hL 𝔫 Z P.depth
            (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V (𝔠.move V) 0 F)) p.2.1 p.2.2 p.1‖ ≤
          (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc p.1)) ^ 4 := by
  obtain ⟨c₁, hc₁, hlast⟩ := hbox.exists_isMoveOn_of_isPairCentre hc₁₄ hC₂₄
  obtain ⟨Kc, c₂, hKc, hc₂, hconf⟩ := hS.exists_plaquetteActionOn_pairLabelConfig_zero_eq hMc
  obtain ⟨c₃, Cg, hc₃, -, hmin⟩ := hS.exists_isMovedConfig_pairMinimiser
  replace hmin := @hmin eMc hMc
  have hB₆ := Kd.B₆_nonneg
  have hB₃ := K.B₃_pos
  have ha₁ := K.a₁v_pos
  have hCd := Kd.one_le_Cd
  have hCd' : 0 < |Kd.Cd'| + 1 := by positivity
  have hL₀ : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  obtain ⟨A, hA⟩ : ∃ A, A = √(N : ℝ) * ((L : ℝ) ^ 2 * K.B₃) + 1 := ⟨_, rfl⟩
  have hA₀ : 0 < A := by rw [hA]; positivity
  refine ⟨Kc, min (min c₂ (c₃ / K.B₃)) (min (min K.a₁v (K.a₁v / (|Kd.Cd'| + 1))) (1 / 512 / A)),
    hKc, by positivity, fun a ha hac ↦ ?_⟩
  simp only [le_min_iff] at hac
  obtain ⟨⟨hac₂, hac₃⟩, ⟨hac₁, hac₄⟩, hac₅⟩ := hac
  rw [le_div_iff₀ (by positivity)] at hac₃ hac₄ hac₅
  obtain ⟨c₄, hc₄, hconf⟩ := hconf a ha hac₂
  obtain ⟨D, hD⟩ : ∃ D, D = 6 * (1 + Kd.B₆ + L * Kd.B₆) := ⟨_, rfl⟩
  have hD₀ : 0 < D := by rw [hD]; positivity
  refine ⟨min c₁ (min (c₄ / 6) (min (min (2 * a) c₃) (1 / 512) / D)), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX R ε rd V F Z hZ hrd hrdε hsm hs 𝔠 h𝔠
  replace hsm := hsm.trans (min_le_left _ _)
  simp only [le_min_iff] at hs
  obtain ⟨-, hs₄, hs₅⟩ := hs
  rw [le_div_iff₀ hD₀] at hs₅
  simp only [le_min_iff] at hs₅
  obtain ⟨⟨hs₅, hs₆⟩, hs₇⟩ := hs₅
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 7 :=
    one_le_pow₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'))
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hKc₀ : 0 ≤ Kc := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = 6 * (C₂₄ * (C.M : ℝ) ^ 7 * rd) := ⟨_, rfl⟩
  have hy₀ : 0 < y := by rw [hy]; positivity
  obtain ⟨b, hb⟩ : ∃ b, b = labelMoveSize C P.toOperationParams Kc C₂₄ rd := ⟨_, rfl⟩
  rw [← hb] at hs₄ hs₅ hs₆ hs₇
  have hpow : Kc ^ P.depth * y ≤ 6 * b := by
    rw [hb, hy, labelMoveSize, pow_succ]
    have h₁ : C₂₄ * (C.M : ℝ) ^ 7 * rd ≤ (1 + C₂₄ * (C.M : ℝ) ^ 7) * rd := by nlinarith
    calc _ = 6 * (Kc ^ P.depth * 1 * (C₂₄ * (C.M : ℝ) ^ 7 * rd)) := by ring
      _ ≤ 6 * (Kc ^ P.depth * Kc * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hKc (by positivity)) h₁
          (by positivity) (by positivity)) (by norm_num)
  have hyb : y ≤ 6 * b := (le_mul_of_one_le_left hy₀.le (one_le_pow₀ hKc)).trans hpow
  have hb₀ : 0 ≤ b := by linarith
  have hbB : 0 ≤ b * Kd.B₆ := by positivity
  have hbL : 0 ≤ b * (L * Kd.B₆) := by positivity
  rw [hD] at hs₅ hs₆ hs₇
  have hBy : Kd.B₆ * y ≤ 6 * (b * Kd.B₆) :=
    (mul_le_mul_of_nonneg_left hyb hB₆).trans_eq (by ring)
  have hmove (i) (hi : i ≤ C.k) := ((hlast h𝔫 h𝔱 hZ hsm hrd hrdε h𝔠).2 i hi).1
  rw [← hy] at hmove
  have hdata : hX.realLabelData hL 𝔫 Z.data Z.coord P.depth = Z.data :=
    hX.realLabelData_of_not_lt hL 𝔫 (by omega)
  refine ⟨fun w ↦ ?_, fun {p} hp ↦ ?_⟩
  · have h0 : hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F w (𝔠, 0) =
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w (hX.pairLabelConfig hL 𝔫 Z
          (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V (𝔠.move V)
            (0 : hX.BoxCoordinates hL hG).toField F)
          (0 : ℓ.ComplexStageCoordinates P.toOperationParams X hG).toForms 0) := rfl
    have hA0 : (0 : ℓ.ComplexStageCoordinates P.toOperationParams X hG).toForms = fun _ _ ↦ 0 :=
      funext₂ fun m hm ↦ Label.ComplexStageCoordinates.toForms_zero m hm
    rw [h0, hA0, Label.IsSmallOld.BoxCoordinates.toField_zero]
    exact hconf h𝔫 h𝔱 hZ.isRegularCentre hZ.coord_eq hy₀ (hpow.trans (by linarith)) hmove w
  have ha₂ : 0 ≤ 2 * a := by positivity
  have hm := (hmin h𝔫 (hX := hX) (hL := hL) ha₂
    ((mul_le_mul_of_nonneg_right (le_abs_self _) ha₂).trans (by linarith)) (by linarith)
    hZ.isRegularCentre hdepth.le hy₀.le (hyb.trans (by nlinarith)) (by linarith) (by linarith)
    (by rw [hdata]; exact hmove)).2
  have hreg := h𝔫.realLabelConfig_mem_regularFields ha₂ hac₁
    (hZ.isRegularCentre.isRegularData P.depth hdepth.le)
  rw [← hZ.isRegularCentre.restrict_field P.depth hdepth.le] at hreg
  refine (hm.norm_actionTerm_le (by positivity) hreg ?_ ?_ hp).trans
    (DomainSeq.spacing_div_pow_le_of_Ω_subset _ (hX.boxHoleSeq_Ω_subset hL 𝔫))
  · rw [h𝔫.L_eq]
    calc √(N : ℝ) * ((L : ℝ) ^ 2 * (K.B₃ * (2 * a))) = 2 * a * (A - 1) := by rw [hA]; ring
      _ ≤ _ := by linarith
  · rw [h𝔫.L_eq]
    calc (L : ℝ) * (Kd.B₆ * y) ≤ L * (6 * (b * Kd.B₆)) := mul_le_mul_of_nonneg_left hBy hL₀
      _ ≤ _ := by linarith

/-- **The terms of the background of the box on the polydisc** (Core, `prop:wilson-local-complex`,
Step B, (B0); `prop:box-pair`(i), (ii)): there are `0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and `c > 0`, chosen
before the lattice, the label and the fields, with the following property.  Let `ε` satisfy
`eq:box-general-smallness` with `c₁₀''` and `C₂₄M⁷ε ≤ c`, let the plaquettes of `V` in `X` be at
most `ε`, and let `‖𝔠‖_∞ ≤ ε`.  Then the objects of the box at `e^{i𝔠}V` are defined, and the term
of each plaquette of `X` in the action of `U^r_0[e^{i𝔠}V]` is at most `(a₀/a_i)⁴`, `i` the layer of
the base point in `{Ω^Y_i}`. -/
theorem HasSupportMovedMinimiser.exists_norm_actionTerm_pairBoxConfig_le
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL28 : 28 ≤ L)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄) :
    ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesAxialOrMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) {ε : ℝ}, 0 < ε →
      (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀'' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀'' →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c → ∀ {V : GField G (C.cellNum n)},
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ ε →
      𝔫.cubeTest.IsBoxPairDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R)
          (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) (𝔠.move V) ∧
      ∀ {p}, p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) →
        ‖actionTerm (ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ ε V (𝔠.move V)) p.2.1 p.2.2 p.1‖ ≤
          (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc p.1)) ^ 4 := by
  have hB₆ := Kd.B₆_nonneg
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨c₁, c₂, Cg, h₁, h₂, h₃, hc₂, -, H⟩ := hS.exists_isMovedConfig_pairBoxConfig hK hL28 hMc hc
    hb hc₁₀' hc₁₄ hC₂₄ hbox (α₀ := 1 / 512 / (√(N : ℝ) * (L : ℝ) ^ 2 + 1)) (by positivity)
  refine ⟨c₁, min c₂ (1 / 1024 / (L * Kd.B₆ + 1)), h₁, h₂, h₃, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε h16 h5 hsm V hV R 𝔠 h𝔠
  obtain ⟨hs₁, hs₂⟩ := le_min_iff.1 hsm
  rw [le_div_iff₀ (by positivity)] at hs₂
  have hx₀ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := by positivity
  obtain ⟨hdef, ⟨α, hα, hαc, hreg⟩, hm⟩ := H h𝔫 h𝔱 hX hε le_rfl h16 h5 hs₁ hV R (W := 𝔠.move V)
    fun b _ ↦ ⟨_, extendLieC_mem_lieC 𝔠 b,
      (norm_le_pi_norm _ b).trans ((norm_extendLieC_le 𝔠).trans h𝔠), rfl⟩
  rw [le_div_iff₀ (by positivity)] at hαc
  refine ⟨hdef, fun {p} hp ↦ ?_⟩
  refine (hm.norm_actionTerm_le hα hreg ?_ ?_ hp).trans
    (DomainSeq.spacing_div_pow_le_of_Ω_subset _ (hX.boxHoleSeq_Ω_subset_freeSeq_Ω hL 𝔫))
  · rw [h𝔫.L_eq]
    linarith
  · rw [h𝔫.L_eq]
    linarith

end CoreLean.WilsonLoop
