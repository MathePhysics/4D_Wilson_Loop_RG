module

public import CoreLean.WilsonLoop.Core.BoxBackgroundCovariance
public import CoreLean.WilsonLoop.Core.FreeDataCriticalPoint
public import CoreLean.WilsonLoop.Core.FreeDataEntryGauge
public import CoreLean.WilsonLoop.Core.FreeDataGradient
public import CoreLean.WilsonLoop.Core.SmallPlaquettesNhds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CriticalPointFamily

/-!
# The fields `e^{i(c + y)} V` of the box and their critical points

Core `prop:free-data`, "The contraction": the critical field is sought in the form
`e^{iB(B')} e^{iB'} V^e` with `B(B')` on the bonds of `𝖻_Λ` which are not in `𝗀_Λ` and `B'` on the
outer bonds. This file defines these fields for values in `𝔤` and gives the holomorphic family of
critical points, from the theorem on families of critical points applied to the least action.

## Main definitions

* `GaugeGroup.LieSpace.glueLie`: the variation `a + y` with values in `𝔤`, the real points of
  `glueLieC` (`glueLieC_inclₗᵢ`).
* `CubeTestParams.boxField`: the field `e^{i(c + y)} V`.

## Main statements

* `CubeTestParams.IsFreeDataAction.exists_boxField_critical`: for each outer field `y` one critical
  point in the ball, holomorphic in `y`, and the only minimum there for real `y`.
* `CubeTestParams.boxField_eq_vary`, `boxField_mem_extensions`, `plaqSmallOn_boxField`: the field
  as a variation on `𝖻_Λ`, as an extension, and its plaquettes.

## References

Core, `prop:free-data`, "The contraction", (ii), (iii).
-/

@[expose] public section

open Filter Topology Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type*} {S T : Finset β}

/-- **The variation `a + y`** with values in `𝔤`, for `a` on `S` and `y` on `T`. -/
def glueLie (a : L2 hG S) (y : T → G.lie) (b : β) : LieSpace hG :=
  open scoped Classical in
  if h : b ∈ S then a ⟨b, h⟩ else if h : b ∈ T then .mk (y ⟨b, h⟩).1 (y ⟨b, h⟩).2 else 0

variable {a : L2 hG S} {y : T → G.lie} {b : β}

theorem glueLie_of_mem (h : b ∈ S) : glueLie a y b = a ⟨b, h⟩ := by
  simp [glueLie, h]

theorem glueLie_of_mem_right (h : b ∉ S) (h' : b ∈ T) :
    glueLie a y b = .mk (y ⟨b, h'⟩).1 (y ⟨b, h'⟩).2 := by
  simp [glueLie, h, h']

theorem glueLie_of_notMem (h : b ∉ S) (h' : b ∉ T) : glueLie a y b = 0 := by
  simp [glueLie, h, h']

variable (hG) in
/-- A field with values in `𝔤`, as one with values in `𝔤ᶜ`. -/
def lieFieldC (y : T → G.lie) : T → G.lieCSubmodule hG :=
  fun c ↦ ⟨y c, lie_subset_lieC (y c).2⟩

/-- `glueLie` is the restriction of `glueLieC` to the real fields. -/
theorem glueLieC_inclₗᵢ (a : L2 hG S) (y : T → G.lie) :
    glueLieC hG S T ((bondForm hG S).inclₗᵢ a, lieFieldC hG y) = fun b ↦ val (glueLie a y b) := by
  funext b
  by_cases h : b ∈ S
  · rw [glueLieC_of_mem h, coe_ofInner_inclₗᵢ_apply, glueLie_of_mem h]
  by_cases h' : b ∈ T
  · rw [glueLieC_of_mem_right h h', glueLie_of_mem_right h h']
    rfl
  · rw [glueLieC_of_notMem h h', glueLie_of_notMem h h', map_zero]

/-- The size of the variation `a + y`, in the operator norm. -/
theorem norm_val_glueLie_le [NeZero N] [Fintype β] {t : ℝ} (ha : ‖a‖ ≤ t)
    (hy : ‖lieFieldC hG y‖ ≤ t) :
    ‖fun b ↦ val (glueLie a y b)‖ ≤ Real.sqrt (2 * N) * t := by
  rw [← glueLieC_inclₗᵢ]
  refine (norm_glueLieC_le _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact max_le (((bondForm hG S).inclₗᵢ.norm_map a).trans_le ha) hy

end CoreLean.GaugeGroup.LieSpace

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {C : CubeSystem}
  {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)} {m R₁ : ℕ} {V V₀ : GField G (C.cellNum n)}
  {α r Cg κ ρ Γ a ε σ s : ℝ} {Φ : (Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) → ℂ}

namespace CubeTestParams

variable (P V) in
/-- **The field `e^{i(c + y)} V`** (Core `prop:free-data`), for `c` on the bonds of the box which
are not in `𝗀_Λ` and `y` on the outer bonds, with values in `𝔤`. -/
def boxField (c : LieSpace.L2 P.hG (C.freeBonds n hn Λ)) (y : C.outerBonds n hn Z Λ → G.lie) :
    GField G (C.cellNum n) :=
  expField P.hG V (glueLie c y)

/-- **The critical points of the least action on the fields of the box** (Core `prop:free-data`,
"The contraction"): for every outer field `y` of size at most `ε` there is exactly one critical
point `f y` in the ball of radius `a`; it is holomorphic in `y`, `‖f y‖ ≤ σ`, and for `y` with
values in `𝔤` it is a field `b` with values in `𝔤`, the only minimum of the least action of
`e^{i(c + y)} V` in the ball. -/
theorem IsFreeDataAction.exists_boxField_critical
    (h : P.IsFreeDataAction 𝔱 n hn Z Λ m R₁ V α r Cg Φ)
    (hc : (bondForm P.hG (C.freeBonds n hn Λ)).IsCoerciveHolomorphic
      {y | ∀ c, (y c : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie} (Φ ∘ P.boxVariation n hn Z Λ) ρ Γ κ)
    (hκ : 0 < κ) (ha₀ : 0 ≤ a) (ha : 3 * a < ρ) (hΓ : 18 * Γ * a ≤ κ * ρ ^ 2)
    (hρ : Real.sqrt (2 * N) * ρ ≤ r) (hρ₁ : Real.sqrt (2 * N) * ρ ≤ 1 / 20) (hε : ε ≤ a)
    (hσ : σ ≤ a) (hg : ∀ y, ‖y‖ ≤ ε →
      ‖RealForm.partialDual (Φ ∘ P.boxVariation n hn Z Λ) (0, y)‖ ≤ κ * σ / 2) :
    ∃ f : (C.outerBonds n hn Z Λ → G.lieCSubmodule P.hG) →
        (bondForm P.hG (C.freeBonds n hn Λ)).WithInner,
      DifferentiableOn ℂ f {y | ‖y‖ ≤ ε} ∧ (∀ y, ‖y‖ ≤ ε → ‖f y‖ ≤ σ) ∧
      ∀ y : C.outerBonds n hn Z Λ → G.lie, ‖lieFieldC P.hG y‖ ≤ ε →
        ∃ b, (bondForm P.hG (C.freeBonds n hn Λ)).inclₗᵢ b = f (lieFieldC P.hG y) ∧
          ∀ c, ‖c‖ ≤ a →
            P.freeAction 𝔱 n hn Z (P.boxField V b y) ≤ P.freeAction 𝔱 n hn Z (P.boxField V c y) ∧
            (P.freeAction 𝔱 n hn Z (P.boxField V c y) = P.freeAction 𝔱 n hn Z (P.boxField V b y) ∨
              GField.IsCriticalOn (C.bondsMeeting n hn Λ) (P.freeAction 𝔱 n hn Z)
                (P.boxField V c y) → c = b) := by
  let e := bondForm P.hG (C.freeBonds n hn Λ)
  let J := P.boxVariation n hn Z Λ
  have h₀ : (0 : C.outerBonds n hn Z Λ → G.lieCSubmodule P.hG) ∈
      {y | ∀ c, (y c : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie} := fun _ ↦ G.zero_mem_lie
  have hg' (y) (hy : ‖y‖ ≤ ε) : ‖RealForm.partialDual (Φ ∘ J) (0, y)‖ ≤ κ * a / 2 :=
    (hg y hy).trans (by gcongr)
  have hs : 0 < Real.sqrt (2 * N) := Real.sqrt_pos.2 (by
    have : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    linarith)
  have haρ : Real.sqrt (2 * N) * a < Real.sqrt (2 * N) * ρ := by gcongr; linarith
  obtain ⟨f, hf, H⟩ := hc.exists_differentiableOn_partialDual_eq_zero h₀ hκ ha₀ ha hΓ
  refine ⟨f, hf.mono fun y hy ↦ ⟨hy.trans hε, hg' y hy⟩, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · refine (H y (hy.trans hε) (hg' y hy)).2.2.2.trans ?_
    calc 2 * (κ⁻¹ * ‖RealForm.partialDual (Φ ∘ J) (0, y)‖) ≤ 2 * (κ⁻¹ * (κ * σ / 2)) := by
          gcongr; exact hg y hy
      _ = σ := by field_simp
  obtain ⟨hfa, hf₀, -, -⟩ := H _ (hy.trans hε) (hg' _ hy)
  obtain ⟨b, hb, hmin, huniq⟩ := hc.exists_isMinOn_of_partialDual_eq_zero h₀ hκ ha hΓ
    (fun c ↦ (y c).2) (hy.trans hε) (hg' _ hy) hfa hf₀
  have hba : ‖b‖ ≤ a := by rwa [← hb, e.inclₗᵢ.norm_map] at hfa
  -- the least action of `e^{i(c + y)} V`
  have hact (c) (hca : ‖c‖ ≤ a) : P.freeAction 𝔱 n hn Z (P.boxField V c y) =
      P.freeAction 𝔱 n hn Z V + ((Φ ∘ J) (e.inclₗᵢ c, lieFieldC P.hG y)).re := by
    have hle := (norm_val_glueLie_le hca (hy.trans hε)).trans (haρ.le.trans hρ)
    refine (h.freeAction_expField hle).2.trans ?_
    rw [← glueLieC_inclₗᵢ]
    rfl
  refine ⟨b, hb, fun c hca ↦ ⟨?_, fun hcrit ↦ huniq c (mem_closedBall_zero_iff.2 hca) ?_⟩⟩
  · rw [hact b hba, hact c hca]
    exact (add_le_add_iff_left _).2 (hmin (mem_closedBall_zero_iff.2 hca))
  · refine hcrit.imp (fun he ↦ ?_) fun hcr ↦ ?_
    · rw [hact b hba, hact c hca, add_right_inj] at he
      exact fun c' hc' ↦ he.trans_le (hmin hc')
    · have hv := norm_val_glueLie_le hca (hy.trans hε)
      have hp : ‖(e.inclₗᵢ c, lieFieldC P.hG y)‖ ≤ a :=
        max_le ((e.inclₗᵢ.norm_map c).trans_le hca) (hy.trans hε)
      have hmem : (e.inclₗᵢ c, lieFieldC P.hG y) ∈ Metric.ball (0 : e.WithInner × _) ρ :=
        mem_ball_zero_iff.2 (by linarith)
      have hcr' := (h.isCriticalOn_expField_iff ((hv.trans_lt haρ).trans_le hρ) fun b ↦
        ((norm_le_pi_norm (fun b ↦ val (glueLie c y b)) b).trans_lt
          (hv.trans_lt haρ)).trans_le hρ₁).1 hcr
      refine (HasFDerivAt.fderiv (Complex.reCLM.hasFDerivAt.comp c
        (hc.hasFDerivAt_comp_inclₗᵢ hmem))).trans ?_
      ext d
      have hd := h.partialDual_comp_boxVariation (p := (e.inclₗᵢ c, lieFieldC P.hG y))
        ((mul_le_mul_of_nonneg_left hp hs.le).trans (haρ.le.trans hρ)) (e.inclₗᵢ d)
      refine (congrArg Complex.re hd).trans ?_
      rw [CubeTestParams.boxVariation, glueLieC_inclₗᵢ, glueLieC_inclₗᵢ_zero]
      refine hcr' _ fun b hb ↦ Function.extend_apply' _ _ _ fun ⟨x, hx⟩ ↦
        hb (hx ▸ (mem_sdiff.1 x.2).1)

/-! ### The fields `e^{i(c + y)} V` -/

omit [CompactSpace G.carrier]

section boxField

variable {c : LieSpace.L2 P.hG (C.freeBonds n hn Λ)} {y : C.outerBonds n hn Z Λ → G.lie}
  {b : Fin 4 × Site (C.cellNum n)}

omit [NeZero N] in
/-- Off the bonds which carry `c` the field `e^{i(c + y)} V` is `e^{iy} V`. -/
theorem boxField_apply_of_notMem (hb : b ∉ C.freeBonds n hn Λ) :
    P.boxField V c y b.1 b.2 = GField.vary _ y 1 V b.1 b.2 := by
  rw [boxField, expField_apply]
  by_cases h : b ∈ C.outerBonds n hn Z Λ
  · rw [glueLie_of_mem_right hb h, GField.vary_of_mem _ _ _ h]
    congr 1
    refine Subtype.ext ?_
    rw [GaugeGroup.coe_oneParam, coe_expChart, val_mk, Complex.ofReal_one, mul_one]
  · rw [glueLie_of_notMem hb h, expChart_zero, one_mul, GField.vary_of_notMem _ _ _ h]

omit [NeZero N] in
/-- The outer bonds do not carry `c`. -/
theorem _root_.CoreLean.WilsonLoop.Scales.notMem_outerBonds_of_mem_bondsMeeting
    (hb : b ∈ C.bondsMeeting n hn Λ) : b ∉ C.outerBonds n hn Z Λ :=
  fun h ↦ (Scales.mem_outerBonds.1 h).2 hb

omit [NeZero N] in
/-- On the entry bonds the field `e^{i(c + y)} V` is `V`. -/
theorem boxField_apply_of_mem_entryBonds (hb : b ∈ C.entryBonds n hn Λ) :
    P.boxField V c y b.1 b.2 = V b.1 b.2 := by
  rw [boxField_apply_of_notMem fun h ↦ (mem_sdiff.1 h).2 hb, GField.vary_of_notMem]
  exact Scales.notMem_outerBonds_of_mem_bondsMeeting (Scales.entryBonds_subset_bondsMeeting _ hb)

omit [NeZero N] in
/-- The field `e^{i(c + y)} V` is an extension of `e^{iy} V₀` if `V` is one of `V₀`. -/
theorem boxField_mem_extensions (hV : V ∈ GField.extensions (C.bondsMeeting n hn Λ) V₀) :
    P.boxField V c y ∈
      GField.extensions (C.bondsMeeting n hn Λ) (GField.vary (C.outerBonds n hn Z Λ) y 1 V₀) := by
  intro b hb
  rw [boxField_apply_of_notMem fun h ↦ hb (mem_sdiff.1 h).1]
  by_cases h : b ∈ C.outerBonds n hn Z Λ
  · rw [GField.vary_of_mem _ _ _ h, GField.vary_of_mem _ _ _ h, hV b hb]
  · rw [GField.vary_of_notMem _ _ _ h, GField.vary_of_notMem _ _ _ h, hV b hb]

omit [NeZero N] in
/-- The field `e^{i(c + y)} V` is `e^{ic} e^{iy} V`, with `c` as a variation on `𝖻_Λ`. -/
theorem boxField_eq_vary :
    P.boxField V c y = GField.vary (C.bondsMeeting n hn Λ)
      (fun b ↦ ⟨val (glueLie (T := C.outerBonds n hn Z Λ) c (fun _ ↦ ⟨0, G.zero_mem_lie⟩) b),
        LieSpace.val_mem _⟩) 1 (GField.vary _ y 1 V) := by
  funext μ x
  by_cases hb : (μ, x) ∈ C.bondsMeeting n hn Λ
  · have hb' := Scales.notMem_outerBonds_of_mem_bondsMeeting (Z := Z) hb
    rw [GField.vary_of_mem _ _ _ hb, GField.vary_of_notMem _ _ _ hb', boxField, expField_apply]
    congr 1
    refine Subtype.ext ?_
    rw [GaugeGroup.coe_oneParam, coe_expChart, Complex.ofReal_one, mul_one]
    by_cases hS : (μ, x) ∈ C.freeBonds n hn Λ
    · rw [glueLie_of_mem hS, glueLie_of_mem hS]
    · rw [glueLie_of_notMem hS hb', glueLie_of_notMem hS hb']
  · rw [GField.vary_of_notMem _ _ _ hb]
    exact boxField_apply_of_notMem (b := (μ, x)) fun h ↦ hb (mem_sdiff.1 h).1

/-- The plaquettes of `e^{i(c + y)} V`. -/
theorem plaqSmallOn_boxField (hV : C.PlaqSmallOn n hn Z ε V) (hc : ‖c‖ ≤ a)
    (hy : ‖lieFieldC P.hG y‖ ≤ a) :
    C.PlaqSmallOn n hn Z (ε + 4 * (Real.sqrt (2 * N) * a)) (P.boxField V c y) :=
  hV.of_expU (B := fun b ↦ val (glueLie c y b))
    ⟨fun _ ↦ LieSpace.val_mem _, norm_val_glueLie_le hc hy⟩ fun b ↦ by
      rw [boxField, expField_apply, Subgroup.coe_mul, coe_expChart]

end boxField

end CubeTestParams

end CoreLean.WilsonLoop
