module

public import CoreLean.WilsonLoop.Core.CellChartData
public import CoreLean.WilsonLoop.Core.CriticalAffineField
public import CoreLean.WilsonLoop.Core.SameNumbers
public import CoreLean.WilsonLoop.Proof.CellKernel
public import CoreLean.WilsonLoop.Proof.FamilyCoefficientBound

/-!
# The energy of a cell on the small and on the large tori — Core `lem:cell-energy`

The two halves of the proof of Core `lem:cell-energy` (`Continuum Limit Drafts/BALABAN_CORE.tex`).
With `n = ℓ_𝕋/a_{j+1}` the energy of a cell is at most a multiple of `n² E₀ a_{j+1}⁴ |F|²` on every
torus, and it is exponentially small in `n` if `n` is at least a number which depends on the
constants only.

## Main statements

* `CoreLean.WilsonLoop.DensityConstants.exists_norm_cellEnergy_le_sq`: every torus.
* `CoreLean.WilsonLoop.DensityConstants.exists_norm_cellEnergy_le_of_le_cellNum`: the large tori.
* `CoreLean.WilsonLoop.DensityConstants.exists_hasFieldBounds_subAction`: the family less its
  counterterm at the small fields.

## References

* Core `lem:cell-energy`, `prop:near-derivatives`, `def:reference-coefficient`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Lattices GaugeGroup Set
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The powers of the lemma**: `M⁴ n² t` is at most the sum of its two errors if `t ≤ X`. -/
theorem pow_four_mul_sq_mul_le_add {M n X Y t : ℝ} (hM : 1 ≤ M) (hn : 1 ≤ n) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (ht : t ≤ X) : M ^ 4 * n ^ 2 * t ≤ M ^ 8 * n ^ 8 * X + M ^ 10 * Y := by
  have h : M ^ 4 * n ^ 2 ≤ M ^ 8 * n ^ 8 := mul_le_mul (pow_le_pow_right₀ hM (by norm_num))
    (pow_le_pow_right₀ hn (by norm_num)) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans
    ((mul_le_mul_of_nonneg_right h hX).trans (le_add_of_nonneg_right (by positivity)))

/-- **The two parts of the energy on the large tori**: the part of the minimal configurations, with
the constant `C_b`, and the difference of the fine fields, with `c₁ K₁`. -/
private theorem energy_le_of_large {e Cb c₁ K₁ T M n x y X Y w z : ℝ} (hT : 0 ≤ T) (hCb : 0 ≤ Cb)
    (hc₁ : 0 ≤ c₁) (hK₁ : 0 ≤ K₁) (hM : 1 ≤ M) (hn : 1 ≤ n) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : x ≤ X) (hy : y ≤ Y) (hw : w ≤ X) (hz : z ≤ X)
    (h : e ≤ Cb * T * (x + y) + M ^ 4 * c₁ * (K₁ * (w + Real.exp 3 * z)) * (n ^ 2 * T)) :
    e ≤ (Cb + c₁ * K₁ * (1 + Real.exp 3)) * (T * (M ^ 8 * n ^ 8 * X + M ^ 10 * Y)) := by
  have h3 := Real.exp_pos 3
  have h₁ : 1 ≤ M ^ 8 * n ^ 8 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) (one_le_pow₀ hn)
  have h₂ : 1 ≤ M ^ 10 := one_le_pow₀ hM
  have a₁ : x + y ≤ M ^ 8 * n ^ 8 * X + M ^ 10 * Y :=
    add_le_add (hx.trans (le_mul_of_one_le_left hX h₁)) (hy.trans (le_mul_of_one_le_left hY h₂))
  linear_combination h + mul_le_mul_of_nonneg_left a₁ (mul_nonneg hCb hT) +
    mul_le_mul_of_nonneg_left (pow_four_mul_sq_mul_le_add hM hn hX hY hw)
      (show 0 ≤ c₁ * K₁ * T by positivity) +
    mul_le_mul_of_nonneg_left (pow_four_mul_sq_mul_le_add hM hn hX hY hz)
      (show 0 ≤ c₁ * K₁ * Real.exp 3 * T by positivity)

namespace DensityConstants

/-- **A family less its counterterm is regular at the small fields** (Core `lem:cell-energy`): its
terms are holomorphic, bounded and gauge invariant at the pairs of the fields with `‖𝐀‖_X ≤ ρ`, with
the bound `A E₀`. The numbers `ρ` and `A` depend on `L`, the numbers `P₀`, `M`, `α₀`, `α₁`, `κ` and
`K₉` only. -/
theorem exists_hasFieldBounds_subAction {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) (eM : ℕ) {α₀ α₁ κ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ) (K₉ : ℝ) :
    ∃ ρ > (0 : ℝ), ∃ A ≥ (0 : ℝ), ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ → Pp.βd ≤ P₀.βb →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ →
      ∀ {ℓr β : ℝ}, 0 ≤ ℓr → c.IsRefCoeff K₉ ℓr hj E E₀ β →
        HasFieldBounds Pp.setting.pair hj (E.subAction β).toTermFamily ρ (A * E₀) κ := by
  by_cases hodd : Odd L
  swap
  · exact ⟨1, one_pos, 0, le_rfl, fun C hC ↦ absurd (hC ▸ C.odd_L) hodd⟩
  obtain ⟨α, hα, -, A, hA, H⟩ := exists_isRegular_subAction hL hP₀ eM hα₀ hα₁ hκ K₉
  obtain ⟨a, c₀, ha, hc₀, H'⟩ := exists_hasFieldBounds_toTermFamily (G := G) _
    (SeqDom.torus L hodd (by omega)) P₀ hP₀
  refine ⟨c₀ * min (min α a) (min α₁ a), by positivity, A, hA, ?_⟩
  intro C hCL hCM c hc Pp hPp hβd j hj E E₀ hE ℓr β hℓ hβ
  exact H' Pp hCL hPp (hCL ▸ hL) hj _ (lt_min hα ha) (lt_min hα₁ ha) (min_le_right _ _)
    (min_le_right _ _) ((H C hCL hCM c hc Pp hPp hβd hj E hE hℓ hβ).mono fun X ↦
      pairSpace_mono (min_le_left _ _) (min_le_left _ _) (min_le_left _ _))

/-- **The energy of a cell is at most `C M⁴ n² E₀ a_{j+1}⁴ |F|²`**, `n = ℓ_𝕋/a_{j+1}` (Core
`lem:cell-energy` on the tori with a bounded `n`). The number `C` depends on `L`, the numbers `P₀`,
`M`, `α₀`, `α₁`, `κ` and `K₉` only, not on the step or on the torus. -/
theorem exists_norm_cellEnergy_le_sq {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) (eM : ℕ)
    {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ)
    (K₉ : ℝ) :
    ∃ C₁ ≥ (0 : ℝ), ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ → Pp.βd ≤ P₀.βb →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ →
      ∀ {ℓr β : ℝ}, 0 ≤ ℓr → c.IsRefCoeff K₉ ℓr hj E E₀ β →
      8 * (C.pi (j + 1) hj).side ≤ C.size → 16 ≤ C.cellNum (j + 1) →
      ∀ (b : (C.pi (j + 1) hj).Idx), ∀ x₀ ∈ (C.pi (j + 1) hj).sites b,
      ∀ {F : Fin 4 → Fin 4 → LieSpace c.hG} {f : ℝ}, (∀ κ' ν, ‖F κ' ν‖ ≤ f) →
        ‖E.cellEnergy (C.spacing 0) c.hG β
            (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4))
            ((C.pi (j + 1) hj).sites b) x₀ fun κ' ν ↦ LieSpace.val (F κ' ν)‖ ≤
          C₁ * (C.M ^ 4 * C.cellNum (j + 1) ^ 2 * (E₀ * (C.spacing (j + 1) ^ 2 * f) ^ 2)) := by
  obtain ⟨ρ, hρ, A, hA, Hfb⟩ := exists_hasFieldBounds_subAction hL hP₀ eM hα₀ hα₁ hκ K₉
  refine ⟨domainSumBound * (4 * A / ρ ^ 2) * N, mul_nonneg (mul_nonneg domainSumBound_nonneg
    (by positivity)) N.cast_nonneg, ?_⟩
  intro C hCL hCM c hc Pp hPp hβd j hj E E₀ hE ℓr β hℓ hβ h8 hn b x₀ hx₀ F f hF
  have hE₀ := hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩
  refine (RegularFamily.norm_cellEnergy_le_sq (Hfb C hCL hCM c hc Pp hPp hβd hj E hE hℓ hβ) hρ
    (mul_nonneg hA hE₀) (by linarith) h8 hn hx₀ hF).trans_eq ?_
  ring

/-- **Core `lem:cell-energy` on the large tori**: if `n = ℓ_𝕋/a_{j+1}` is at least a number `n₁`
which depends on the constants only, the energy of a cell has the bound of the lemma. The energy is
the form `fieldForm` at `L^F` (`RegularFamily.cellEnergy_eq_fieldForm`). It is compared with the
form at the critical field `W` with the averages of `χL^F` (`exists_criticalAffineField`), and this
is the polarisation of the part of the cell at data which are affine near the centre
(`exists_norm_partialForm_affine_le`). The rate `δ` is at most `1/(16M)`, so it depends on the block
size: the domains which leave the cube of the side `⅛ ℓ_𝕋` have `d(X) ≥ n/(16M) − 3` only. -/
theorem exists_norm_cellEnergy_le_of_le_cellNum (hsimple : G.IsSimple) {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβ₀ : 0 < βd) (hβ₁ : βd < 1) (hβd : βd ≤ P₀.βb) (eM : ℕ)
    {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ)
    (K₉ : ℝ) :
    ∃ C₂ ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∃ n₁ : ℕ, ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ → Pp.βd = βd →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 0 ≤ ℓr → c.IsRefCoeff K₉ ℓr hj E E₀ β →
      8 * (C.pi (j + 1) hj).side ≤ C.size → n₁ ≤ C.cellNum (j + 1) →
      ∀ (b : (C.pi (j + 1) hj).Idx), ∀ x₀ ∈ (C.pi (j + 1) hj).sites b,
      ∀ {F : Fin 4 → Fin 4 → LieSpace c.hG} {f : ℝ}, (∀ κ' ν, ‖F κ' ν‖ ≤ f) →
        ‖E.cellEnergy (C.spacing 0) c.hG β
            (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4))
            ((C.pi (j + 1) hj).sites b) x₀ fun κ' ν ↦ LieSpace.val (F κ' ν)‖ ≤
          C₂ * (E₀ * (C.spacing (j + 1) ^ 2 * f) ^ 2 *
            ((C.M : ℝ) ^ 8 * (C.cellNum (j + 1) : ℝ) ^ 8 * Real.exp (-δ * C.cellNum (j + 1)) +
              (C.M : ℝ) ^ 10 * Real.exp (-δ * (ℓr / C.L ^ (j + 1))))) := by
  obtain ⟨ρ, hρ, A, hA, Hfb⟩ :=
    exists_hasFieldBounds_subAction hL hP₀ eM hα₀ hα₁ (by linarith : _ ≤ κ) K₉
  obtain ⟨K, hK, r, hr, n₀, Hcrit⟩ :=
    exists_criticalAffineField G.lieInput_of_compactSpace L hβ₀ hβ₁
  obtain ⟨Cb, hCb, δb, hδb, Hb⟩ :=
    exists_norm_partialForm_affine_le hsimple hL hP₀ eM hα₀ hα₁ hκ K₉
  set c₁ : ℝ := domainSumBound * (4 * A / ρ ^ 2) with hc₁
  have hc₁' : 0 ≤ c₁ := mul_nonneg domainSumBound_nonneg (by positivity)
  have hM₀ : (0 : ℝ) < (L : ℝ) ^ eM := pow_pos (Nat.cast_pos.2 (by omega)) _
  set δ := min δb (min r (1 / (16 * (L : ℝ) ^ eM)))
  have hδ : 0 < δ := lt_min hδb (lt_min hr (by positivity))
  refine ⟨Cb + c₁ * (K * (2 * √N + K) + (√N + K) ^ 2) * (1 + Real.exp 3),
    by positivity, δ, hδ, max n₀ 48, ?_⟩
  intro C hCL hCM c hc Pp hPp hPβ j hj E E₀ hE hcov ℓr β hℓ₀ hβ h8 hlarge b x₀ hx₀ F f hF
  have hE₀ := hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩
  have hf₀ : 0 ≤ f := (norm_nonneg _).trans (hF 0 0)
  have hM : (C.M : ℝ) = (L : ℝ) ^ eM := by rw [CubeSystem.M, hCL, hCM]; push_cast; rfl
  have hM₁ : (1 : ℝ) ≤ C.M := Nat.one_le_cast.2 (pow_pos C.L_pos _)
  have hfb := Hfb C hCL hCM c hc Pp hPp (hPβ.trans_le hβd) hj E hE hℓ₀ hβ
  have hκ₁ : 2 ^ 9 * (6 * Real.log 2 + 1) + 1 ≤ κ := by linarith
  have hT₀ : 0 ≤ E₀ * (C.spacing (j + 1) ^ 2 * f) ^ 2 := by positivity
  have hn48 : 48 ≤ C.cellNum (j + 1) := (le_max_right _ _).trans hlarge
  have hn₁ : (1 : ℝ) ≤ C.cellNum (j + 1) := Nat.one_le_cast.2 (by omega)
  have hexp {δ' t : ℝ} (h : δ ≤ δ') (ht : 0 ≤ t) : Real.exp (-δ' * t) ≤ Real.exp (-δ * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg h) ht)
  have hδ₁ : δ ≤ δb := min_le_left _ _
  have hδ₂ : δ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : δ ≤ 1 / (16 * (L : ℝ) ^ eM) := (min_le_right _ _).trans (min_le_right _ _)
  have hc₀ := CubeSystem.abs_nc_centre_sub_le h8 hx₀
  have hF₀ (κ' ν : Fin 4) : ‖(C.spacing 0 • F) κ' ν‖ ≤ C.spacing 0 * f := by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (C.spacing_pos 0).le]
    exact mul_le_mul_of_nonneg_left (hF κ' ν) (C.spacing_pos 0).le
  obtain ⟨W, hWQ, hWc, hW⟩ := Hcrit C.toScales hCL
    (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) (j + 1)
    (hj.trans (Nat.le_add_left _ _)) ((le_max_left _ _).trans hlarge) _ x₀ hc₀ _ _ hF₀
  obtain ⟨z⟩ := zone_chart_univ _ G.isClosed_mats
    (SeqDom.torus L (hCL ▸ C.odd_L) (by omega)) P₀ hP₀ C.seqDom Pp.setting.pair hCL
    hPp Pp.setting.layer_ϱb.ge
    (Pp.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)) (Nat.succ_pos j) hj
  have h₁ := hfb.fieldForm_lieLift_eq_partialForm hρ (hsimple.simpleLie _) G.isClosed_mats
    G.isConnected_carrier (hPp.aV0_eq ▸ hP₀.2.2.2.1) z
    (siteBox ((C.pi (j + 1) hj).centre b) C.halfRadius) ((C.pi (j + 1) hj).sites b) hWc
    (by rw [hWQ])
  obtain ⟨hB, F₂, hF₂, hBa⟩ := exists_affine_smul_levelAverage_cutAffineField hn48 b hc₀ hF rfl
  have h₂ := Hb C hCL hCM c hc Pp hPp (hPβ.trans_le hβd) hj E hE hcov hℓ₀ hβ z
    b hB (fun μ ↦ hB _) hF₂ hBa
  rw [← h₁] at h₂
  have h₃ := RegularFamily.norm_fieldForm_halfRadius_sub_cellEnergy_le hfb hρ
    (mul_nonneg hA hE₀) hκ₁ h8 (by omega) hx₀ hF hK.le (W := W) (r := r) fun Z ↦ ?_
  · rw [norm_sub_rev] at h₃
    have h₄ := (norm_le_norm_add_norm_sub' _ _).trans (add_le_add h₂ h₃)
    refine energy_le_of_large (T := E₀ * (C.spacing (j + 1) ^ 2 * f) ^ 2)
      (K₁ := K * (2 * √N + K) + (√N + K) ^ 2) (c₁ := c₁) hT₀ hCb hc₁' (by positivity) hM₁ hn₁
      (Real.exp_pos (-δ * C.cellNum (j + 1))).le
      (Real.exp_pos (-δ * (ℓr / C.L ^ (j + 1)))).le (hexp hδ₁ (Nat.cast_nonneg _))
      (hexp hδ₁ (by positivity)) (hexp hδ₂ (Nat.cast_nonneg _)) (hexp hδ₃ (Nat.cast_nonneg _))
      (h₄.trans_eq ?_)
    rw [hc₁, hM]
    field_simp
  · obtain ⟨hW₁, hW₂⟩ := hW Z
    have hβe : Pp.setting.pair.βd = βd := hPβ
    have hsp := C.toScales.spacing_eq_pow_mul (j + 1)
    rw [hβe]
    refine ⟨fun hZ ↦ (hW₁ hZ).trans_eq ?_, fun hZ ↦ (hW₂ hZ).trans ?_⟩
    · rw [hsp]
      ring
    · have h₅ : 0 ≤ Real.exp (-r * C.cellNum (j + 1)) * (C.spacing (j + 1) ^ 2 * f) := by
        positivity
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h₅ hn₁) hK.le)
        |>.trans_eq (by ring)
      rw [hsp]
      ring

end DensityConstants

end CoreLean.WilsonLoop
