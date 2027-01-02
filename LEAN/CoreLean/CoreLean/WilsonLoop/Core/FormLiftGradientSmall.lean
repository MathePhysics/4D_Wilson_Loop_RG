module

public import CoreLean.WilsonLoop.Core.AverageDivergence
public import CoreLean.WilsonLoop.Core.FormLiftGradient
import CoreLean.WilsonLoop.Core.AverageGaugeField
import CoreLean.WilsonLoop.Core.AverageLift
import CoreLean.WilsonLoop.Core.AverageStepCongr
import CoreLean.WilsonLoop.Core.BlockTransportUnitary
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.FormDefectCurlSources
import CoreLean.WilsonLoop.Core.PullBackPairs
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.StraightLiftLocalBounds
import CoreLean.WilsonLoop.GaugeGroup.ExpUnitary

/-!
# The transpose of the lift on a gradient, at a small field

At the trivial configuration the transposed lift maps a source `∇ᵀt` of run B to a source `∇ᵀt'` of
run A (`exists_firstLiftT_one_gradUT_eq`). This file proves the same at a field which is small near
the cut-off domain, up to a source without gradient of the size `a_j⁻¹ sup ‖t‖`. This is the dual
form of the gradient part of Supplement `lem:form-lift`(iii).

## Main statements

* `MultiscaleAverages.exists_norm_straightLiftT_gradUT_sub_le`: one step of the torus, at a field
  which is near `1` around one site.
* `MultiscaleAverages.exists_norm_straightLiftT_gradUT_sub_gauge_le`: the same for a field which is
  near `1` after a gauge transformation.
* `Lattices.SeqDom.IsLocalShift.IsSmallNearCut.exists_gauge`: the gauge of the region of smallness.
* `Lattices.SeqDom.IsLocalShift.exists_firstLiftT_gradUT_eq`: the statement for the two runs.

## Implementation notes

The links in the gauge of the region of smallness are within `α a₋₁/a_j` of `1`. The transposed
lift and the two gradients change by this factor, and a gradient costs `a₋₁⁻¹`, so that every error
is of the size `a_j⁻¹`. The gauge transformation of the definition of smallness has values in the
gauge group on the whole torus. So `t'` is bounded at every site, also where the field is arbitrary.
The cut may be any set of sites, because it stands inside the lift at both fields.

## References

Supplement `lem:form-lift`(ii), (iii), `def:two-local-sequences`(iii), `prop:form-galerkin`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages WalkLocal WilsonLoop
  LatticePaths Blocks BlockHolonomies RelativeAverage PairConcrete Transports

variable {N : ℕ}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦
  LogM (W : Matrix (Fin N) (Fin N) ℂ)

namespace MultiscaleAverages

/-- **The average of a field which is near `1` around one site**: the averages at the coarse bonds
which end at `y` are unitary and within `40 L ε` of `1` (Supplement `lem:form-lift`, the gauge of
the cube). -/
theorem norm_Mcfg_sub_one_le_of_near [NeZero N] {h m k j : ℕ} (hj : j < k)
    {W : Config N (nn h m k j)} (y : Site (nn h m k (j + 1))) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : 1024 * ((2 * h + 1 : ℕ) : ℝ) * ε ≤ 1)
    (hW : ∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
      IsU (W b.1 b.2) ∧ ‖(W b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε) (μ : Fin 4) :
    IsU (Mcfg h m k (fun _ ↦ True) logM j W μ (y - unit _ μ)) ∧
      ‖(Mcfg h m k (fun _ ↦ True) logM j W μ (y - unit _ μ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        40 * (((2 * h + 1 : ℕ) : ℝ) * ε) := by
  set X := siteBox (up h m k j y) (5 * (2 * h + 1))
  have hp : IsNearOnePair (W.restrictOn X) (W.restrictOn X) ε 0 :=
    .restrictOn hε le_rfl fun b hb ↦
      ⟨(hW b hb).1, (hW b hb).1, (hW b hb).2, (hW b hb).2, by simp⟩
  have he : Mcfg h m k (fun _ ↦ True) logM j W μ (y - unit _ μ) =
      Mcfg h m k (fun _ ↦ True) logM j (W.restrictOn X) μ (y - unit _ μ) := by
    rw [Mcfg_LogM, Mcfg_LogM]
    refine (avgM_congr_of_near (four_mul_add_two_le_nn h m k j hj)
      (W.eqOnBondsIn_restrictOn X) (fun z hz ↦ mem_siteBox.2 ?_) μ).symm
    exact (dinf_up_le_of_dinf_up_sub_unit hj hz).trans (by omega)
  rw [he]
  refine ⟨isGaugeField_Mcfg hp.gauge μ _, ?_⟩
  rw [Mcfg_LogM]
  exact (norm_avgM_sub_one_le _ μ hp.near hsmall).2

/-- **The transposed lift on a gradient, at a field near `1` around one site** (the dual form of the
gradient part of Supplement `lem:form-lift`(iii)). Let the links within `5L` of the centre of the
block of `y` be unitary and within `ε` of `1`, and let `‖t‖ ≤ M` there. Then the values of
`𝓛(W)ᵀ∇ᵀ_W t` and `∇ᵀ_{M(W)} t'` at the bonds from `y` differ by at most `C ε |a|⁻¹ M`, with the
tensor `t'` of the trivial configuration. The cut `D` may be any set of sites. -/
theorem exists_norm_straightLiftT_gradUT_sub_le (N h : ℕ) [NeZero N] :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {D : Site (nn h m k (j + 1)) → Prop} {W : Config N (nn h m k j)}
        (y : Site (nn h m k (j + 1))) {ε : ℝ}, 0 ≤ ε → ε ≤ c →
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
        IsU (W b.1 b.2) ∧ ‖(W b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε) →
      ∀ {a : ℂ}, a ≠ 0 → ∀ {t : Form2 N (nn h m k j)} {M : ℝ}, 0 ≤ M →
      (∀ μ ν z, dinf z (up h m k j y) ≤ 5 * (2 * h + 1) → ‖t μ ν z‖ ≤ M) →
      ∀ ν, ‖straightLiftT W hj D (gradUT a W t) ν y -
          gradUT (a * ((2 * h + 1 : ℕ) : ℂ)) (Mcfg h m k (fun _ ↦ True)
            (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) j W) (liftGradientTensor a D t) ν y‖ ≤
        C * ε * ‖a‖⁻¹ * M := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_norm_straightLiftT_sub_le_on_box N h
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLdef
  have hL : 0 < L := by positivity
  refine ⟨min c (1 / (1024 * L)), 16 * K + 1280 * L, by positivity, by positivity, ?_⟩
  intro m k j hj hn D W y ε hε hεc hW a ha t M hM ht ν
  have hεc₁ : ε ≤ c := hεc.trans (min_le_left _ _)
  have hεc₂ : 1024 * L * ε ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (hεc.trans (min_le_right _ _))
    linarith
  -- the sites read by the gradient at a bond which the transposed lift reads
  have hnear {z : Site (nn h m k j)} (hz : dinf z (up h m k j y) ≤ 9 * h + 3) (μ : Fin 4) :
      dinf (z - unit _ μ) (up h m k j y) ≤ 5 * (2 * h + 1) :=
    (dinf_triangle _ z _).trans ((Nat.add_le_add (dinf_sub_unit z μ) hz).trans (by omega))
  have hlink {z : Site (nn h m k j)} (hz : dinf z (up h m k j y) ≤ 9 * h + 3) (μ : Fin 4) :=
    hW (μ, z - unit _ μ) (mem_bondsIn.2 ⟨mem_siteBox.2 (hnear hz μ), mem_siteBox.2 (by
      rw [sub_add_cancel]
      omega)⟩)
  have hup (μ : Fin 4) : dinf (up h m k j (y - unit _ μ)) (up h m k j y) ≤ 2 * h + 1 :=
    (dinf_up_le hj _ _).trans ((Nat.mul_le_mul_left _ (dinf_sub_unit y μ)).trans_eq (mul_one _))
  -- the field in the lift
  have h₁ := (H hj hn (D := D) (W := W) (W' := 1) y hε hεc₁ hε (fun b hb ↦
    ⟨(hW b hb).1, IsU.one, (hW b hb).2, by simpa using hε, by simpa using (hW b hb).2⟩)
    (g := gradUT a W t) (M := 8 * ‖a‖⁻¹ * M) (by positivity) (fun κ z hz ↦
    norm_gradUT_apply_le (fun μ ↦ (hlink hz μ).1) (fun μ ↦ ht μ κ z (by omega))
      fun μ ↦ ht μ κ _ (hnear hz μ)) ν).2
  -- the field in the gradient of run B
  have h₂ := (H hj hn (D := D) (W := 1) (W' := 1) y le_rfl hc.le le_rfl
    (fun _ _ ↦ ⟨IsU.one, IsU.one, by simp⟩) (g := gradUT a W t - gradUT a 1 t)
    (M := 8 * ‖a‖⁻¹ * ε * M) (by positivity) (fun κ z hz ↦
      norm_gradUT_sub_gradUT_apply_le (fun μ ↦ (hlink hz μ).1) (fun _ ↦ IsU.one)
        (fun μ ↦ by simpa using (hlink hz μ).2) fun μ ↦ ht μ κ _ (hnear hz μ)) ν).1
  rw [map_sub, straightLiftT_one_gradUT hj hn ha, Pi.sub_apply, Pi.sub_apply] at h₂
  -- the field in the gradient of run A
  have hb := norm_Mcfg_sub_one_le_of_near hj y hε hεc₂ hW
  have h₃ := norm_gradUT_sub_gradUT_apply_le (a := a * ((2 * h + 1 : ℕ) : ℂ)) (U := 1)
    (t := liftGradientTensor a D t) (ν := ν) (x := y) (M := 4 * L * M)
    (ε := 40 * (L * ε)) (fun _ ↦ IsU.one)
    (fun μ ↦ (hb μ).1) (fun μ ↦ (norm_sub_rev _ _).trans_le (hb μ).2)
    fun μ ↦ norm_liftGradientTensor_le hj a D (fun κ ρ z hz ↦ ht κ ρ z
      ((dinf_triangle z (up h m k j (y - unit _ μ)) _).trans (by have := hup μ; omega))) μ ν
  refine ((norm_sub_le_norm_sub_add_norm_sub _ (straightLiftT 1 hj D (gradUT a W t) ν y) _).trans
    (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add h₂ h₃)))).trans_eq ?_
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  rw [norm_mul, Complex.norm_natCast, mul_inv, ← hLdef]
  field_simp
  ring

/-- **The transposed lift on a gradient, at a field near `1` around one site in some gauge** (the
dual form of the gradient part of Supplement `lem:form-lift`(iii)):
`exists_norm_straightLiftT_gradUT_sub_le` for a field whose transform by a unitary `u` is near `1`
within `5L` of the centre of the block. The tensor `t'` is that of the trivial configuration for
`Ad_u t`, transformed back at the centres of the blocks. -/
theorem exists_norm_straightLiftT_gradUT_sub_gauge_le (N h : ℕ) [NeZero N] :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {D : Site (nn h m k (j + 1)) → Prop} {W : Config N (nn h m k j)}
        {u : Site (nn h m k j) → (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ z, IsU (u z)) →
      ∀ (y : Site (nn h m k (j + 1))) {ε : ℝ}, 0 ≤ ε → ε ≤ c →
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))), IsU (W.gauge u b.1 b.2) ∧
        ‖(W.gauge u b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε) →
      ∀ {a : ℂ}, a ≠ 0 → ∀ {t : Form2 N (nn h m k j)} {M : ℝ}, 0 ≤ M →
      (∀ μ ν z, dinf z (up h m k j y) ≤ 5 * (2 * h + 1) → ‖t μ ν z‖ ≤ M) →
      ∀ ν, ‖straightLiftT W hj D (gradUT a W t) ν y -
          gradUT (a * ((2 * h + 1 : ℕ) : ℂ)) (Mcfg h m k (fun _ ↦ True)
            (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) j W)
            (AdF2 (u ∘ up h m k j)⁻¹ (liftGradientTensor a D (AdF2 u t))) ν y‖ ≤
        C * ε * ‖a‖⁻¹ * M := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_straightLiftT_gradUT_sub_le N h
  set K : ℝ := 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * 4
  have hK : 0 ≤ K := by positivity
  refine ⟨min c (1 / (K + 1)), C, by positivity, hC, ?_⟩
  intro m k j hj hn D W u hu y ε hε hεc hW a ha t M hM ht ν
  have hs : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * (4 * ε) ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (hεc.trans (min_le_right _ _))
    linarith
  have key := H hj hn (D := D) y hε (hεc.trans (min_le_left _ _)) hW ha (t := AdF2 u t) hM
    (fun μ κ z hz ↦ (SupportCont.opNorm_Ad_unitary (hu z) _).trans_le (ht μ κ z hz)) ν
  rw [gradUT_gauge, straightLiftT_gauge_of_near hj hn hu y hε hs hW, SFCov.Mcfg_gauge h m k j hj]
    at key
  set T := liftGradientTensor a D (AdF2 u t)
  have hT : T = AdF2 (u ∘ up h m k j) (AdF2 (u ∘ up h m k j)⁻¹ T) := by
    funext μ κ z
    simp only [AdF2, Pi.inv_apply, ← Ad_mul, mul_inv_cancel, Ad_one]
  rw [hT, gradUT_gauge, AdF1, Function.comp_apply, ← Ad_sub,
    SupportCont.opNorm_Ad_unitary (hu _)] at key
  exact key

end MultiscaleAverages

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} {s : S.IsLocalShift} in
/-- **The gauge of the region of smallness** (Supplement `def:two-local-sequences`(iii)): a gauge
transformation with values in `G` on the whole torus, after which the links within `12L` of the
centres of the blocks of the cut-off domain are unitary and within `α a₋₁/a_j` of `1`. -/
theorem IsSmallNearCut.exists_gauge [NeZero N] {G : GaugeGroup N}
    {U : Config N (SequenceAverages.N0 s.fine)} {j : ℕ} {α : ℝ} (hU : s.IsSmallNearCut G U j α)
    (hα : α ≤ 2) :
    ∃ u : Site (SequenceAverages.N0 s.fine) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ z, u z ∈ G.carrier) ∧
      ∀ w : Site (nn (hS S) S.mT (S.k + 1) 1),
        w.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
        ∀ b ∈ bondsIn (siteBox (up (hS S) S.mT (S.k + 1) 0 w) (12 * (2 * hS S + 1))),
          IsU (U.gauge u b.1 b.2) ∧
            ‖(U.gauge u b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ α / (S.L : ℝ) ^ j := by
  obtain ⟨Q, hs, hQ⟩ := hU.small
  obtain ⟨_, Y, hY, H⟩ := s.exists_isCollarExtension hU.one_le hα hs hQ
  obtain ⟨u, A, hu, hA, he, hb, -⟩ := hs.exists_exp_chart
  refine ⟨u, hu, fun w hw b hbb ↦ ?_⟩
  have hmem {z} (hz : z ∈ siteBox (up (hS S) S.mT (S.k + 1) 0 w) (12 * (2 * hS S + 1))) : z ∈ Q :=
    (hY z).1 (H.collar w hw z (mem_siteBox.1 hz))
  obtain ⟨h₀, h₁⟩ := mem_bondsIn.1 hbb
  have hL : 0 < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  rw [he _ _ (hmem h₀) (hmem h₁)]
  refine ⟨isU_expU_I_smul (hA _ _).1, (norm_expU_I_smul_sub_one_le (hA _ _).1).trans ?_⟩
  exact (le_div_iff₀' hL).2 (hb _ _ (hmem h₀) (hmem h₁))

/-- The difference of the two gradient sources at a retained bond, in the coordinates of run B
(Supplement `def:two-local-sequences`). -/
private theorem firstLiftT_gradUT_sub_apply_cast {S : SeqDom} (s : S.IsLocalShift)
    (U : Config N (nn (hS S) S.mT (S.k + 1) 0)) (t : Form2 N (nn (hS S) S.mT (S.k + 1) 0))
    (T : Form2 N (nn (hS S) S.mT (S.k + 1) 1)) {μ : Fin 4}
    {w : Site (nn (hS S) S.mT (S.k + 1) 1)}
    (hw : (μ, w.cast (nn_succ_succ (hS S) S.mT S.k 0)) ∈ Form1.bondsIn (· ∈ s.dir)) :
    s.firstLiftT U (gradUT (aC s.fine) U t) μ (w.cast (nn_succ_succ (hS S) S.mT S.k 0)) -
        gradUT (aC S) (firstAverage (fun _ ↦ True) logM U)
          (Form2.castₗ (nn_succ_succ (hS S) S.mT S.k 0) T) μ
          (w.cast (nn_succ_succ (hS S) S.mT S.k 0)) =
      straightLiftT U (Nat.succ_pos S.k)
          (fun z ↦ z.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir)
          (gradUT (aC s.fine) U t) μ w -
        gradUT (aC s.fine * ((2 * hS S + 1 : ℕ) : ℂ))
          (Mcfg (hS S) S.mT (S.k + 1) (fun _ ↦ True) logM 0 U) T μ w := by
  rw [s.firstLiftT_apply_cast U _ hw, firstAverage, ← castₗ_gradUT, Form1.castₗ_apply,
    Form1.cast_apply_cast, mul_comm, ← s.aC_eq_mul_aC_fine]

/-- **The transposed lift of the two runs on a gradient** (the dual form of the gradient part of
Supplement `lem:form-lift`(iii)). If the field `U` of run B is small near the cut, then for every
two-tensor `t` of run B there are a two-tensor `t'` and a one-form `r` of run A with
`χ_A𝓛ᵀ∇ᵀ_U t = χ_A(∇ᵀ_Ũ t' + r)`. If `‖t‖ ≤ M` within `6a₀` of a site `x`, with the spacing `a₀` of
run A, then `‖t'(x)‖ ≤ C M` and `‖r(x)‖ ≤ C a_j⁻¹ M`, with `a_j` in the indices of run B. The
threshold and `C` depend on `N` and `L = 2h + 1` only. -/
theorem exists_firstLiftT_gradUT_eq [NeZero N] (h : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (S : SeqDom), hS S = h → ∀ (s : S.IsLocalShift) (G : GaugeGroup N) (j : ℕ)
      (U : Config N (SequenceAverages.N0 s.fine)), s.IsSmallNearCut G U j c →
    ∀ t : Form2 N (SequenceAverages.N0 s.fine),
    ∃ (t' : Form2 N (SequenceAverages.N0 S)) (r : Form1 N (SequenceAverages.N0 S)),
      s.firstLiftT U (gradUT (aC s.fine) U t) =
        Form1.restrictOn (· ∈ s.dir)
          ((gradUT (aC S) (firstAverage (fun _ ↦ True) logM U) t' :
            Form1 N (SequenceAverages.N0 S)) + r) ∧
      ∀ x, ∀ M : ℝ, 0 ≤ M →
        (∀ μ ν z, dist (s.fine.ef z) (S.ef x) ≤ 6 * sp S.L S.k 0 → ‖t μ ν z‖ ≤ M) →
        (∀ μ ν, ‖t' μ ν x‖ ≤ C * M) ∧ ∀ μ, ‖r μ x‖ ≤ C * (sp S.L s.fine.k j)⁻¹ * M := by
  obtain ⟨c₀, C, hc₀, hC, H⟩ := exists_norm_straightLiftT_gradUT_sub_gauge_le N h
  refine ⟨min 1 c₀, 4 * ((2 * h + 1 : ℕ) : ℝ) + C, by positivity, by positivity, ?_⟩
  intro S hS' s G j U hU t
  subst hS'
  set α := min 1 c₀
  have hα : 0 < α := by positivity
  have hα₁ : α ≤ 1 := min_le_left ..
  have hp : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hsp : 0 < sp S.L s.fine.k j := Lattices.sp_pos S.Lpos j
  obtain ⟨u, hu, hnear⟩ := hU.exists_gauge (hα₁.trans one_le_two)
  have huU (z) : IsU (u z) := G.unitary _ (hu z)
  set ε : ℝ := α / (S.L : ℝ) ^ j
  have hε : 0 ≤ ε := by positivity
  have hεc : ε ≤ c₀ := (div_le_self hα.le hp).trans (min_le_right _ _)
  have hεa : ε * ‖aC s.fine‖⁻¹ ≤ (sp S.L s.fine.k j)⁻¹ := by
    have hη : 0 < eta S.L s.fine.k := eta_pos S.Lpos
    rw [show ‖aC s.fine‖ = eta S.L s.fine.k by
      rw [aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos _).le], sp, mul_inv]
    gcongr
    exact (div_le_div_of_nonneg_right hα₁ (by positivity)).trans_eq (one_div _)
  let e := nn_succ_succ (hS S) S.mT S.k 0
  let D : Site (nn (hS S) S.mT (S.k + 1) 1) → Prop := fun z ↦ z.cast e ∈ s.dir
  have hW (w) (hw : D w) :
      ∀ b ∈ bondsIn (siteBox (up (hS S) S.mT (S.k + 1) 0 w) (5 * (2 * hS S + 1))),
        IsU (U.gauge u b.1 b.2) ∧
          ‖(U.gauge u b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε := fun b hb ↦
    hnear w hw b (bondsIn_mono (fun _ hz ↦
      mem_siteBox.2 ((mem_siteBox.1 hz).trans (by omega))) hb)
  let T : Form2 N (nn (hS S) S.mT (S.k + 1) 1) := AdF2 (u ∘ up (hS S) S.mT (S.k + 1) 0)⁻¹
    (liftGradientTensor (aC s.fine) D (AdF2 u t))
  let g : Form1 N (SequenceAverages.N0 S) :=
    gradUT (aC S) (firstAverage (fun _ ↦ True) logM U) (Form2.castₗ e T)
  let f : Form1 N (SequenceAverages.N0 S) := s.firstLiftT U (gradUT (aC s.fine) U t)
  refine ⟨Form2.castₗ e T, Form1.restrictOn (· ∈ s.dir) (f - g), ?_, fun x M hM ht ↦ ?_⟩
  · funext μ x
    change f μ x = _
    by_cases hx : (μ, x) ∈ Form1.bondsIn (· ∈ s.dir)
    · rw [Form1.restrictOn_apply_of_mem _ hx, Pi.add_apply, Pi.add_apply,
        Form1.restrictOn_apply_of_mem _ hx, Pi.sub_apply, Pi.sub_apply, add_sub_cancel]
    · rw [Form1.restrictOn_apply_of_notMem _ hx]
      exact Form1.restrictOn_apply_of_notMem _ hx
  obtain ⟨w, rfl⟩ := (Site.castEquiv e).surjective x
  rw [Site.castEquiv_apply] at ht ⊢
  have ht' (μ ν z) (hz : dinf z (up (hS S) S.mT (S.k + 1) 0 w) ≤ 5 * (2 * hS S + 1)) :
      ‖t μ ν z‖ ≤ M :=
    ht μ ν z ((s.dist_fine_ef_le_of_dinf_up_le hz).trans (by
      rw [sp, pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (a0_pos S).le))
  refine ⟨fun μ ν ↦ ?_, fun μ ↦ ?_⟩
  · have h₁ : ‖T μ ν w‖ ≤ 4 * ((2 * hS S + 1 : ℕ) : ℝ) * M := by
      refine (SupportCont.opNorm_Ad_unitary (huU _).inv _).trans_le
        (norm_liftGradientTensor_le (Nat.succ_pos S.k) _ _ (fun κ ρ z hz ↦ ?_) μ ν)
      exact (SupportCont.opNorm_Ad_unitary (huU z) _).trans_le (ht' κ ρ z (hz.trans (by omega)))
    have h₂ : Form2.castₗ e T μ ν (w.cast e) = T μ ν w := Form2.cast_apply_cast e T μ ν w
    rw [h₂]
    refine h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) hM)
  · by_cases hx : (μ, w.cast e) ∈ Form1.bondsIn (· ∈ s.dir)
    swap
    · rw [Form1.restrictOn_apply_of_notMem _ hx, norm_zero]
      positivity
    have key := H (m := S.mT) (k := S.k + 1) (j := 0) (Nat.succ_pos S.k) (hU.four_le 0) (D := D)
      huU w hε hεc (hW w hx.1) (aC_ne s.fine) hM ht' μ
    rw [Form1.restrictOn_apply_of_mem _ hx]
    refine ((congrArg norm (firstLiftT_gradUT_sub_apply_cast s U t T hx)).trans_le key).trans ?_
    calc C * ε * ‖aC s.fine‖⁻¹ * M = C * (ε * ‖aC s.fine‖⁻¹) * M := by ring
      _ ≤ C * (sp S.L s.fine.k j)⁻¹ * M := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)

end Lattices.SeqDom.IsLocalShift

end CoreLean
