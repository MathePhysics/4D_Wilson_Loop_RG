module

public import CoreLean.AxialBox
public import CoreLean.GridCellBase
public import CoreLean.WilsonLoop.Core.ChangeOfBase
public import CoreLean.WilsonLoop.Core.RegularFamilies
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzInterpolation

/-!
# The real points of a regular family

Supplement `lem:regular-real-points`: at the real points `ϑ ∈ [-2, 2]` of a regular family
(`IsLocalShift.IsRegularFamily`), the moved field `U'_ϑ = e^{ia_{-1}A'_ϑ}U` and the forms read at
it are controlled by Supplement `lem:change-of-base`.

## Main definitions

* `RegularConditions`: the conditions `eq:regular-conditions` on the constants.
* `BaseForms.toSecondEntryForms`: the forms `(K, ψ, p)` of the second entry of a pair.
* `BaseForms.atCfg`: the forms `𝔰'' = (K, ψ, p'')` of a pair read at its configuration, with
  `p'' = p + (D^*_U - D^*_{U'})K + (D_U - D_{U'})ψ`.

## Main statements

* `ChangeOfBase.exists_localGauge_boxR`: Core `lem:axial-box` gives the local gauge of
  Supplement `lem:change-of-base` on a cube of sites which does not wrap around the torus.
* `IsLocalShift.exists_localGauge_of_isRegularFamily`: the step "The local gauges of `U`".
* `IsLocalShift.IsRegularFamily.cfg_mem`, `IsLocalShift.IsRegularFamily.hs_plaq_cfg_sub_one_le`:
  part (i).
* `IsLocalShift.IsRegularFamily.pow_three_mul_norm_atCfg_p_sub_le`: the bound of `p'' - p` in
  part (ii).
* `norm_sub_le_of_differentiableOn_regularDisc`: the lemma of Schwarz of part (iv), for a
  function of `w`.

## Implementation notes

* Parts (i) and (ii) are proved at the bonds and plaquettes of `X⁺` directly from the bond-local
  forms of `lem:change-of-base`(ii), (iv) (`pow_three_mul_norm_Ds2_add_D0_sub_expMul_le`,
  `hs_plaq_expMul_sub_one_le_add_four_mul_of_plaqIn`), with the form `A'_ϑ` of the family given
  on the whole torus but bounded on `X⁺` only; no cut-off of `A'_ϑ` is needed there.
* The local gauges need a torus on which the cube of half-width `6a₀` does not wrap around
  (`2 ≤ m_𝕋 + k` for run A); the Supplement takes this for granted.
* Part (iv) for functions on the space of pairs, on a given affine line of pairs, is in
  `Core/AffinePairSchwarz.lean`.
* Not yet here: the norm `‖𝔰''_ϑ‖^B_{β_b,1}` of (ii), and the comparison (iii) (through
  `ChangeOfBase.Data` and `lem:change-of-base`(iii)), which gives this line.

## References

Supplement `lem:regular-real-points`, `eq:regular-conditions`, `lem:change-of-base`,
`def:regular-families`, `def:two-run-step`(iv). Core `lem:axial-box`, `lem:activity-term`(b).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Complex

namespace CoreLean.WilsonLoop

open LatticePaths LatticeKappa BlockPaths

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ChangeOfBase

/-- A local gauge with a smaller threshold is one with a larger threshold. -/
theorem LocalGauge.mono {U : Config N n} {R : Set (Site n)} {a r c c' : ℝ}
    (h : LocalGauge G U R a r c) (hc : c ≤ c') : LocalGauge G U R a r c' := by
  obtain ⟨u, B, hu, hB⟩ := h
  exact ⟨u, B, hu, fun μ x hx hx' ↦ ⟨(hB μ x hx hx').1, (hB μ x hx hx').2.1.trans hc,
    (hB μ x hx hx').2.2⟩⟩

/-- The offsets of a cube of half-width `w` have `ℓ¹`-size at most `4w`. -/
theorem natAbs_sum_le_of_inBox {w : ℤ} {v : Fin 4 → ℤ}
    (hv : LatticePaths.InBox (fun _ ↦ -w) (fun _ ↦ w) v) :
    ((Finset.univ.sum fun σ ↦ (v σ).natAbs : ℕ) : ℝ) ≤ 4 * (w : ℝ) := by
  have h (σ : Fin 4) : ((v σ).natAbs : ℤ) ≤ w := by
    rw [Int.natCast_natAbs]
    exact abs_le.2 (hv σ)
  have : ((Finset.univ.sum fun σ ↦ (v σ).natAbs : ℕ) : ℤ) ≤ 4 * w := by
    simp only [Fin.sum_univ_four, Nat.cast_add]
    linarith [h 0, h 1, h 2, h 3]
  rw [← Int.cast_natCast]
  exact_mod_cast this

/-- **The local gauges of a gauge field** (Supplement `lem:regular-real-points`, the step "The
local gauges of `U`", from Core `lem:axial-box`). On a cube `|v|_∞ ≤ w` of sites around `y` whose
plaquettes are at most `α` in `|·|`, with `√N (4w) α ≤ r_G`, the field is `e^{iaB}` in the axial
gauge, with `t‖B‖ ≤ (t/a)(π/2)√N (4w) α`. The cube must not wrap around the torus,
`2w + 2 ≤ n`; the field is read on the bonds of the cube only. -/
theorem exists_localGauge_boxR (G : GaugeGroup N) (hG : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ} [NeZero n] (U : Config N n) (y : Site n) (w : ℤ), 0 ≤ w →
      2 * w + 2 ≤ n →
      (∀ μ z, z ∈ boxR y (fun _ ↦ -w) (fun _ ↦ w) →
        z + unit n μ ∈ boxR y (fun _ ↦ -w) (fun _ ↦ w) → U μ z ∈ G.carrier) →
      ∀ (α a t : ℝ), 0 ≤ α → 0 < a → 0 ≤ t →
      (∀ μ ν x, PlaqIn (boxR y (fun _ ↦ -w) (fun _ ↦ w)) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α) →
      Real.sqrt N * (4 * w) * α ≤ r →
      LocalGauge G U (boxR y (fun _ ↦ -w) (fun _ ↦ w)) a t
        (t / a * (Real.pi / 2 * (Real.sqrt N * (4 * w) * α))) := by
  classical
  obtain ⟨r, hr, H⟩ := AxialBox.axial_box G hG
  refine ⟨r, hr, fun {n} _ U y w hw hn hU α a t hα ha ht hP hrα ↦ ?_⟩
  set R := boxR y (fun _ ↦ -w) (fun _ ↦ w) with hR
  -- the field, cut off outside the bonds of `R`
  let U₀ : Config N n := fun μ z ↦ if z ∈ R ∧ z + unit n μ ∈ R then U μ z else 1
  have hU₀ : IsGField G U₀ := fun μ z ↦ by
    by_cases hz : z ∈ R ∧ z + unit n μ ∈ R
    · simp only [U₀, hz]
      exact hU μ z hz.1 hz.2
    · simp only [U₀, hz, ↓reduceIte]
      exact G.carrier.one_mem
  have hUU₀ (μ z) (h : z ∈ R) (h' : z + unit n μ ∈ R) : U₀ μ z = U μ z := by
    simp only [U₀, h, h', and_self, ↓reduceIte]
  have hplaq (μ ν x) (hx : PlaqIn R μ ν x) : plaq U₀ μ ν x = plaq U μ ν x := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hx
    have h₃' : x + unit n ν + unit n μ ∈ R := by rwa [add_right_comm]
    rw [plaq_eq, plaq_eq, hUU₀ μ x h₀ h₁, hUU₀ ν _ h₁ h₃, hUU₀ μ _ h₂ h₃', hUU₀ ν x h₀ h₂]
  have h0 : LatticePaths.InBox (fun _ ↦ -w) (fun _ ↦ w) 0 :=
    fun _ ↦ ⟨by simpa using hw, by simpa using hw⟩
  obtain ⟨-, -, hB, -⟩ := H U₀ hU₀ y _ _ h0 (4 * w) α (fun v hv ↦ natAbs_sum_le_of_inBox hv) hα
    (fun μ ν x hx ↦ by rw [hplaq μ ν x hx]; exact hP μ ν x hx) hrα
  -- the offset of a site of the cube
  choose! off hoffBox hoffEq using fun z (hz : z ∈ R) ↦ hz
  have hoff {z : Site n} (hz : z ∈ R) {v : Fin 4 → ℤ}
      (hv : LatticePaths.InBox (fun _ ↦ -w) (fun _ ↦ w + 1) v) (e : z = ofs y v) : off z = v := by
    refine AxialRegular.ofs_inj_lt y ((hoffEq z hz).symm.trans e) fun σ ↦ ?_
    have h₁ := hoffBox z hz σ
    have h₂ := hv σ
    simp only at h₁ h₂
    rw [abs_lt]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  let u : Site n → GLN := fun z ↦ if z ∈ R then U₀.hol (stair y (off z) [0, 1, 2, 3] 0) else 1
  have key (μ : Fin 4) (x : Site n) (hx : x ∈ R) (hx' : x + unit n μ ∈ R) :
      ∃ A, A ∈ G.lie ∧ U.gauge u μ x = expU (I • A) ∧
        ‖A‖ ≤ Real.pi / 2 * (Real.sqrt N * (4 * w) * α) := by
    have hv := hoffBox x hx
    have hnext : off (x + unit n μ) = off x + Pi.single μ 1 := by
      refine hoff hx' (fun σ ↦ ?_) ?_
      · have h₁ := hv σ
        simp only at h₁ ⊢
        rw [Pi.add_apply, Pi.single_apply]
        split_ifs <;> constructor <;> linarith [h₁.1, h₁.2]
      · rw [LatticePaths.ofs_add_single, ← hoffEq x hx, one_zsmul]
    have hv' : LatticePaths.InBox (fun _ ↦ -w) (fun _ ↦ w) (off x + Pi.single μ 1) :=
      hnext ▸ hoffBox _ hx'
    obtain ⟨A, hA, he, hle⟩ := hB (off x) μ hv hv'
    refine ⟨A, hA, ?_, hle⟩
    rw [← he, ← hnext, ← hoffEq x hx]
    simp only [Config.gauge, u, hx, hx', ↓reduceIte, Config.val, hUU₀ μ x hx hx']
  choose! A hAmem hAeq hAle using key
  refine ⟨u, fun μ x ↦ ((a⁻¹ : ℝ) : ℂ) • A μ x, fun z ↦ ?_, fun μ x hx hx' ↦ ⟨?_, ?_, ?_⟩⟩
  · by_cases hz : z ∈ R
    · simp only [u, hz, ↓reduceIte]
      exact hU₀.hol_mem _
    · simp only [u, hz, ↓reduceIte]
      exact G.carrier.one_mem
  · exact G.smul_mem_lie (hAmem μ x hx hx') _
  · rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_nonneg.2 ha.le), ← mul_assoc,
      ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hAle μ x hx hx') (div_nonneg ht ha.le)
  · rw [hAeq μ x hx hx', smul_smul, mul_assoc, ← ofReal_mul, mul_inv_cancel₀ ha.ne', ofReal_one,
      mul_one]

end ChangeOfBase

/-! ### The conditions on the constants -/

/-- **Supplement `eq:regular-conditions`** on the constants `(α₁, α_r)` of a regular family, with
the numbers `c_cb`, `C_cb` of Supplement `lem:change-of-base` and `r_G` of Core `lem:axial-box`. -/
structure RegularConditions (N L : ℕ) (rG ccb Ccb α₁ αr : ℝ) : Prop where
  /-- `12π√N α_r ≤ c_cb`: the local gauges are within the threshold of `lem:change-of-base`. -/
  gauge : 12 * Real.pi * Real.sqrt N * αr ≤ ccb
  /-- `24√N L α_r ≤ r_G`: Core `lem:axial-box` applies on the cubes of half-width `6a₀`. -/
  axial : 24 * Real.sqrt N * L * αr ≤ rG
  /-- `α₁ ≤ 2c_cb`: the form is within the threshold of `lem:change-of-base`. -/
  form : α₁ ≤ 2 * ccb
  /-- `C_cb α₁ ≤ α_r`. -/
  rel : Ccb * α₁ ≤ αr
  /-- `α_r ≤ 1/2`. -/
  half : αr ≤ 1 / 2

namespace RegularConditions

variable {L : ℕ} {rG ccb Ccb α₁ αr : ℝ} (h : RegularConditions N L rG ccb Ccb α₁ αr)
include h

/-- `C_cb α₁ ≤ 1/2` (Supplement `lem:regular-real-points`(iii)). The source takes its constants
positive, and then `w_j ≥ 1/(C_cb α₁) ≥ 2`; this reciprocal form needs `0 < C_cb α₁`, so only the
product bound is stated. -/
theorem mul_le_half : Ccb * α₁ ≤ 1 / 2 := h.rel.trans h.half

/-- `4α₁ ≤ α_r` for `C_cb ≥ 4`, the condition of `lem:regular-real-points`(i). -/
theorem four_mul_le (hC : 4 ≤ Ccb) (hα₁ : 0 ≤ α₁) : 4 * α₁ ≤ αr :=
  (mul_le_mul_of_nonneg_right hC hα₁).trans h.rel

/-- `α_r ≥ 0` for `C_cb, α₁ ≥ 0`. -/
theorem nonneg (hC : 0 ≤ Ccb) (hα₁ : 0 ≤ α₁) : 0 ≤ αr := (mul_nonneg hC hα₁).trans h.rel

end RegularConditions

/-- **Supplement `lem:regular-real-points`(iv), the lemma of Schwarz**: a function of `w`,
holomorphic and bounded by `𝖬` on the disc `|w| < w_j = (a_j/a₀)^{β_Δ}/(C_cb α₁)`, changes by at
most `2C_cb α₁ (a₀/a_j)^{β_Δ} 𝖬` between `w = 0` and `w = 1`. The disc is written
`C_cb α₁ (a₀/a_j)^{β_Δ} |w| < 1`, which is the plane for `α₁ = 0`. Of `eq:regular-conditions`
this uses `C_cb α₁ ≤ 1/2` only (`RegularConditions.mul_le_half`). -/
theorem norm_sub_le_of_differentiableOn_regularDisc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Ccb α₁ a₀ aj β M : ℝ} (hη₀ : 0 ≤ Ccb * α₁) (hη : Ccb * α₁ ≤ 1 / 2)
    (ha : 0 < a₀) (haj : a₀ ≤ aj) (hβ : 0 ≤ β) {Φ : ℂ → E}
    (hΦ : DifferentiableOn ℂ Φ {w | Ccb * α₁ * (a₀ / aj) ^ β * ‖w‖ < 1})
    (hM : ∀ w, Ccb * α₁ * (a₀ / aj) ^ β * ‖w‖ < 1 → ‖Φ w‖ ≤ M) :
    ‖Φ 1 - Φ 0‖ ≤ 2 * Ccb * α₁ * (a₀ / aj) ^ β * M := by
  have hq₀ : 0 ≤ (a₀ / aj) ^ β := Real.rpow_nonneg (div_nonneg ha.le (ha.trans_le haj).le) β
  have hq₁ : (a₀ / aj) ^ β ≤ 1 :=
    Real.rpow_le_one (div_nonneg ha.le (ha.trans_le haj).le)
      ((div_le_one (ha.trans_le haj)).2 haj) hβ
  have hle : Ccb * α₁ * (a₀ / aj) ^ β ≤ 1 / 2 :=
    (mul_le_of_le_one_right hη₀ hq₁).trans hη
  have h := Complex.norm_sub_le_two_mul_mul_of_differentiableOn (mul_nonneg hη₀ hq₀)
    (hle.trans (by norm_num)) hΦ hM (hM 1 (by rw [norm_one, mul_one]; linarith))
  rwa [← mul_assoc, ← mul_assoc] at h

/-! ### The forms of a pair read at its configuration -/

section AtCfg

open Lattices SequenceAverages PairConcrete

variable {S : SeqDom}

/-- The three forms `(K, ψ, p)` of the second entry of a pair (Core `def:local-divergence-form`). -/
def BaseForms.toSecondEntryForms (F : BaseForms N S) :
    SecondEntryForms N (SequenceAverages.N0 S) :=
  ⟨F.K, F.ψ, F.p⟩

variable (F : BaseForms N S)

@[simp] theorem BaseForms.toSecondEntryForms_K : F.toSecondEntryForms.K = F.K := rfl
@[simp] theorem BaseForms.toSecondEntryForms_ψ : F.toSecondEntryForms.ψ = F.ψ := rfl
@[simp] theorem BaseForms.toSecondEntryForms_p : F.toSecondEntryForms.p = F.p := rfl

/-- **The forms `𝔰'' = (K, ψ, p'')` of a pair read at its configuration** (Supplement
`lem:regular-real-points`): with `U' = e^{ia₀A'}U`,
`p'' = p + (D^*_U - D^*_{U'})K + (D_U - D_{U'})ψ`, so that `(U', K, ψ, p'')` is the quadruple of
the case (b) of Core `lem:activity-term` of the pair `(U', f^B_𝔰)` (`BaseForms.second_atCfg`). -/
def BaseForms.atCfg (F : BaseForms N S) (U : Config N (SequenceAverages.N0 S)) : BaseForms N S :=
  { F with p := fun μ x ↦ F.p μ x + (Ds2 (aC S) U F.K μ x - Ds2 (aC S) (F.cfg U) F.K μ x) +
      (D0 (aC S) U F.ψ μ x - D0 (aC S) (F.cfg U) F.ψ μ x) }

variable (U : Config N (SequenceAverages.N0 S))

@[simp] theorem BaseForms.atCfg_A : (F.atCfg U).A = F.A := rfl
@[simp] theorem BaseForms.atCfg_K : (F.atCfg U).K = F.K := rfl
@[simp] theorem BaseForms.atCfg_ψ : (F.atCfg U).ψ = F.ψ := rfl
@[simp] theorem BaseForms.atCfg_base : (F.atCfg U).base = F.base := rfl

/-- The configuration is not changed. -/
@[simp] theorem BaseForms.cfg_atCfg : (F.atCfg U).cfg U = F.cfg U := rfl

theorem BaseForms.atCfg_p_sub (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    (F.atCfg U).p μ x - F.p μ x = Ds2 (aC S) U F.K μ x - Ds2 (aC S) (F.cfg U) F.K μ x +
      (D0 (aC S) U F.ψ μ x - D0 (aC S) (F.cfg U) F.ψ μ x) := by
  simp only [atCfg]
  abel

/-- **The second entry is the same**: `f^B_{𝔰''}` at `U'` is `f^B_𝔰` at `U`. -/
theorem BaseForms.second_atCfg : (F.atCfg U).second (F.cfg U) = F.second U := by
  funext μ x
  simp only [second, atCfg]
  abel

end AtCfg

end CoreLean.WilsonLoop

namespace CoreLean.Lattices.SeqDom.IsLocalShift

open Set Metric SequenceAverages SequenceOperators PairConcrete RetainedSmallField LatticePaths
  LatticeKappa WilsonLoop WilsonLoop.ChangeOfBase

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {A : SeqDom} {s : A.IsLocalShift}
  {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
  {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)} {j : ℕ}
  {X : Set (Tor (ellT A.L A.mT))} {α₀ α₁ αr : ℝ} {U : Config N (SequenceAverages.N0 s.fine)}
  {F : ℂ → BaseForms N s.fine}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "W" => fineSet s.fine (plusDomain A X)
local notation "L" => ((2 * hS A + 1 : ℕ) : ℤ)

/-- A bound of a supremum over a set bounds each value. -/
private theorem mul_le_of_mul_supOn_le {α : Type*} [Finite α] {P : α → Prop} {f : α → ℝ}
    {a : α} {c d : ℝ} (ha : P a) (hc : 0 ≤ c) (h : c * supOn P f ≤ d) : c * f a ≤ d :=
  (mul_le_mul_of_nonneg_left (le_supOn ha) hc).trans h

omit [NeZero N] in
/-- `L a_{-1} = a₀ ≤ a_j`. -/
theorem L_mul_a0_fine_le_sp (j : ℕ) : (A.L : ℝ) * a0 s.fine ≤ sp s.fine.L s.fine.k (j + 1) := by
  rw [L_mul_a0_fine, fine_L, fine_k, A.sp_shift j, sp]
  have hL : (1 : ℝ) ≤ A.L := by exact_mod_cast A.Lpos
  exact le_mul_of_one_le_left (a0_pos A).le (one_le_pow₀ hL)

omit [NeZero N] in
/-- The fine sites of run B within `6a₀` of a fine site of `X` lie in `X⁺` (Supplement
`def:regular-families`). -/
theorem boxR_subset_fineSet_plusDomain {z : Site (SequenceAverages.N0 s.fine)}
    (hz : s.fine.ef z ∈ X) : boxR z (fun _ ↦ -(6 * L)) (fun _ ↦ 6 * L) ⊆ W := by
  rintro _ ⟨v, hv, rfl⟩
  refine mem_cthickening_of_dist_le _ _ _ _ hz ?_
  rw [dist_eq_norm, GridMaps.norm_ef_sub, ← L_mul_a0_fine (s := s)]
  have hd : Blocks.dinf (ofs z v) z ≤ 6 * A.L :=
    GridMaps.dinf_ofs_le z fun ν ↦ by
      rw [abs_le, L_eq A]
      push_cast
      exact hv ν
  have hd' : (Blocks.dinf (ofs z v) z : ℝ) ≤ 6 * A.L := by exact_mod_cast hd
  nlinarith [a0_pos s.fine]

omit [NeZero N] in
/-- The cube of half-width `6L` does not wrap around the torus of run B when `m_𝕋 + k ≥ 2`. -/
theorem two_mul_add_two_le_N0 (hA : 2 ≤ A.mT + A.k) :
    2 * (6 * L) + 2 ≤ (SequenceAverages.N0 s.fine : ℤ) := by
  have hL : 3 ≤ 2 * hS A + 1 := L_eq A ▸ A.three_le_L
  have hp : (2 * hS A + 1) ^ 3 ≤ (2 * hS A + 1) ^ (A.mT + (A.k + 1)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 9 * (2 * hS A + 1) ≤ (2 * hS A + 1) ^ 3 := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hL hL)
  have : 2 * (6 * (2 * hS A + 1)) + 2 ≤ SequenceAverages.N0 s.fine := by
    rw [s.N0_fine]
    simp only [MultiscaleAverages.nn, Nat.sub_zero]
    omega
  exact_mod_cast this

/-- **The local gauges of `U`** (Supplement `lem:regular-real-points`, the step "The local
gauges of `U`"): at a fine site `z` of run B in `X`, the gauge field of a regular family is
`e^{ia_{-1}B}` in an axial gauge on the cube of half-width `6a₀` around `z`, with
`a_j‖B‖ ≤ 12π√N α_r`, once `24√N L α_r ≤ r_G` (the second condition of `eq:regular-conditions`,
with `r_G` the number of Core `lem:axial-box`). The torus is asked to be large enough for the
cube not to wrap around it. -/
theorem exists_localGauge_of_isRegularFamily (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ {hG : G.LieInput} {A : SeqDom} {s : A.IsLocalShift}
      {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
      {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)} {j : ℕ}
      {X : Set (Tor (ellT A.L A.mT))} {α₀ α₁ αr : ℝ} {U : Config N (SequenceAverages.N0 s.fine)}
      {F : ℂ → BaseForms N s.fine},
      s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F → 0 ≤ αr →
      24 * Real.sqrt N * A.L * αr ≤ r → 2 ≤ A.mT + A.k →
      ∀ z, s.fine.ef z ∈ X →
        LocalGauge G U (boxR z (fun _ ↦ -(6 * ((2 * hS A + 1 : ℕ) : ℤ)))
          (fun _ ↦ 6 * ((2 * hS A + 1 : ℕ) : ℤ))) (a0 s.fine) (sp s.fine.L s.fine.k (j + 1))
          (12 * Real.pi * Real.sqrt N * αr) := by
  obtain ⟨r, hr, H⟩ := exists_localGauge_boxR G hGc
  refine ⟨r, hr, fun {hG A s QA QB Lt j X α₀ α₁ αr U F} h hαr hrG hA z hz ↦ ?_⟩
  have hsub := boxR_subset_fineSet_plusDomain (s := s) hz
  have ha := a0_pos s.fine
  have ht := Lattices.sp_pos (k := s.fine.k) s.fine.Lpos (j + 1)
  have hLa := L_mul_a0_fine_le_sp (s := s) j
  have hq : (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2 ≤ 1 := by
    refine pow_le_one₀ (by positivity) ((div_le_one ht).2 (le_trans ?_ hLa))
    nlinarith [(Nat.one_le_cast (α := ℝ)).2 A.Lpos]
  have hLℝ : (((2 * hS A + 1 : ℕ) : ℤ) : ℝ) = A.L := by
    rw [L_eq A]
    push_cast
    ring
  have hg := H U z (6 * ((2 * hS A + 1 : ℕ) : ℤ)) (by positivity) (two_mul_add_two_le_N0 hA)
    (fun μ z hz hz' ↦ h.real_mem μ z ⟨hsub hz, hsub hz'⟩)
    (αr * (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2) _ _ (by positivity) ha ht.le
    (fun μ ν x hx ↦ ?_) ?_
  · refine hg.mono ?_
    rw [Int.cast_mul, hLℝ]
    have e : sp s.fine.L s.fine.k (j + 1) / a0 s.fine * (Real.pi / 2 * (Real.sqrt N *
        (4 * (((6 : ℤ) : ℝ) * A.L)) * (αr * (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2))) =
        12 * Real.pi * Real.sqrt N * αr *
          ((A.L : ℝ) * a0 s.fine / sp s.fine.L s.fine.k (j + 1)) := by
      field_simp
      push_cast
      ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one ht).2 hLa)
  · rcases eq_or_ne μ ν with rfl | hμν
    · rw [plaq_self, Units.val_one, sub_self, SupportCont.hs_zero]
      positivity
    · exact h.plaq μ ν x hμν (hx.mono hsub)
  · rw [Int.cast_mul, hLℝ]
    calc Real.sqrt N * (4 * (((6 : ℤ) : ℝ) * A.L)) *
          (αr * (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2)
        = 24 * Real.sqrt N * A.L * αr * (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2 := by
          push_cast
          ring
      _ ≤ 24 * Real.sqrt N * A.L * αr := mul_le_of_le_one_right (by positivity) hq
      _ ≤ r := hrG

/-! ### Parts (i) and (ii) -/

variable {t : ℝ}

/-- The bound `a_j‖A'_ϑ‖_∞ ≤ α₁/2` of a regular family at a real point, at one bond of `X⁺`. -/
theorem IsRegularFamily.sp_mul_norm_A_le (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F)
    (ht : t ∈ Icc (-2 : ℝ) 2) {μ : Fin 4} {x : Site (SequenceAverages.N0 s.fine)}
    (hx : x ∈ bondsOf W μ) : sp s.fine.L s.fine.k (j + 1) * ‖(F t).A μ x‖ ≤ α₁ / 2 :=
  mul_le_of_mul_supOn_le (P := fun q : Fin 4 × Site _ ↦ q.2 ∈ bondsOf W q.1) (a := (μ, x)) hx
    (Lattices.sp_pos (k := s.fine.k) s.fine.Lpos _).le (h.real_form_sup t ht)

/-- The bound `a_j²‖∇_UA'_ϑ‖_∞ ≤ α₁/2` of a regular family at a real point, at one plaquette of
`X⁺`. -/
theorem IsRegularFamily.sp_sq_mul_norm_gradU_le
    (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F) (ht : t ∈ Icc (-2 : ℝ) 2) {μ ν : Fin 4}
    {x : Site (SequenceAverages.N0 s.fine)} (hx : PlaqIn W μ ν x) :
    sp s.fine.L s.fine.k (j + 1) ^ 2 * ‖Transports.gradU (aC s.fine) U (F t).A (μ, ν) x‖ ≤
      α₁ / 2 :=
  mul_le_of_mul_supOn_le (P := fun q : Fin 4 × Fin 4 × Site _ ↦ PlaqIn W q.1 q.2.1 q.2.2)
    (a := (μ, ν, x)) hx (by positivity) (h.real_form_grad t ht)

/-- **Supplement `lem:regular-real-points`(i), the values**: `U'_ϑ = e^{ia_{-1}A'_ϑ}U` is a gauge
field on the bonds of `X⁺` at the real points. -/
theorem IsRegularFamily.cfg_mem (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F)
    (ht : t ∈ Icc (-2 : ℝ) 2) {μ : Fin 4} {x : Site (SequenceAverages.N0 s.fine)}
    (hx : x ∈ bondsOf W μ) : (F t).cfg U μ x ∈ G.carrier :=
  G.carrier.mul_mem (((h.real t ht).A μ x hx).2 _) (h.real_mem μ x hx)

/-- **Supplement `lem:regular-real-points`(i)**: at the real points, the plaquettes of
`U'_ϑ = e^{ia_{-1}A'_ϑ}U` on `X⁺` are at most `(3/2)α_r(a_{-1}/a_j)²`, which is
`(3/2)L⁻²α_r(a_{-1}/a_{j-1})²`, the bound of Supplement `def:two-run-step`(iv) for the step from
`a_{j-1}` to `a_j` with the number `(3/2)L⁻²α_r`. From Supplement `lem:change-of-base`(iv) with
`C_cb = 4` (`hs_plaq_expMul_sub_one_le_add_four_mul_of_plaqIn`); of `eq:regular-conditions` this
uses `C_cbα₁ ≤ α_r` and `α₁ ≤ 2c_cb ≤ 2` only. -/
theorem IsRegularFamily.hs_plaq_cfg_sub_one_le (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F)
    (hα : 4 * α₁ ≤ αr) (hα₁ : α₁ ≤ 2) (ht : t ∈ Icc (-2 : ℝ) 2) {μ ν : Fin 4}
    {x : Site (SequenceAverages.N0 s.fine)} (hμν : μ ≠ ν) (hx : PlaqIn W μ ν x) :
    hs ((CoreLean.plaq ((F t).cfg U) μ ν x : Mat) - 1) ≤
      3 / 2 * αr * (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2 := by
  have H := hs_plaq_expMul_sub_one_le_add_four_mul_of_plaqIn (a0_pos s.fine)
    (Lattices.sp_pos (k := s.fine.k) s.fine.Lpos (j + 1)) (ρ := α₁ / 2) (by linarith)
    (fun i z hz hz' ↦ h.real_mem i z ⟨hz, hz'⟩) (fun i z hz hz' ↦ (h.real t ht).A i z ⟨hz, hz'⟩)
    (fun i z hz hz' ↦ h.sp_mul_norm_A_le ht ⟨hz, hz'⟩) hx (h.sp_sq_mul_norm_gradU_le ht hx)
    (h.sp_sq_mul_norm_gradU_le ht hx.swap) (h.plaq μ ν x hμν hx)
  refine H.trans ?_
  have : 0 ≤ (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2 := by positivity
  nlinarith

/-- **Supplement `lem:regular-real-points`(ii), the third form**: at the real points,
`a_j³‖p''_ϑ - p_ϑ‖ ≤ (5/2)α₀α₁` at the interior bonds of `X⁺`, where
`p''_ϑ = p_ϑ + (D^*_U - D^*_{U'_ϑ})K_ϑ + (D_U - D_{U'_ϑ})ψ_ϑ` (`BaseForms.atCfg`). From Supplement
`lem:change-of-base`(ii) with `ϱ = α₁/2`, `γ_𝔰 = α₀/2`; the condition `α₁ ≤ 1/9` is
`α₁ ≤ 2c_cb` of `eq:regular-conditions` with `c_cb ≤ 1/18`. -/
theorem IsRegularFamily.pow_three_mul_norm_atCfg_p_sub_le
    (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F) (hα₁ : α₁ ≤ 1 / 9)
    (ht : t ∈ Icc (-2 : ℝ) 2) {μ : Fin 4} {x : Site (SequenceAverages.N0 s.fine)}
    (hx : IsInteriorBond s.fine W μ x) :
    sp s.fine.L s.fine.k (j + 1) ^ 3 * ‖((F t).atCfg U).p μ x - (F t).p μ x‖ ≤
      5 / 2 * α₀ * α₁ := by
  have hf := h.real_forms t ht
  have hr := Lattices.sp_pos (k := s.fine.k) s.fine.Lpos (j + 1)
  have har : a0 s.fine ≤ sp s.fine.L s.fine.k (j + 1) := by
    refine le_trans ?_ (L_mul_a0_fine_le_sp (s := s) j)
    nlinarith [(Nat.one_le_cast (α := ℝ)).2 A.Lpos, a0_pos s.fine]
  have hW (ν : Fin 4) (hν : ν ≠ μ) := (hx.2 ν hν).2
  rw [BaseForms.atCfg_p_sub]
  refine (pow_three_mul_norm_Ds2_add_D0_sub_expMul_le (ρ := α₁ / 2) (γ := α₀ / 2)
    (a0_pos s.fine) har (by linarith) (h.real_mem μ x hx.1) (fun ν hν ↦ ?_)
    (h.sp_mul_norm_A_le ht hx.1) (fun ν hν ↦ ?_) (fun ν hν ↦ ?_) ?_).trans_eq (by ring)
  · exact h.real_mem ν _ ⟨(hW ν hν).1, (hW ν hν).2.2.1⟩
  · exact h.sp_mul_norm_A_le ht ⟨(hW ν hν).1, (hW ν hν).2.2.1⟩
  · exact mul_le_of_mul_supOn_le
      (P := fun q : Fin 4 × Fin 4 × Site _ ↦ q.1 ≠ q.2.1 ∧ PlaqIn W q.1 q.2.1 q.2.2)
      (a := (ν, μ, x - unit _ ν)) ⟨hν, (hW ν hν).swap⟩ (by positivity) hf.K_sup
  · exact mul_le_of_mul_supOn_le (P := fun z : Site _ ↦ z ∈ W) (a := x + unit _ μ) hx.1.2
      (by positivity) hf.ψ_sup

end CoreLean.Lattices.SeqDom.IsLocalShift
