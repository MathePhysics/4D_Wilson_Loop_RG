module

public import CoreLean.WilsonLoop.Core.DivergenceRelations
public import CoreLean.WilsonLoop.Core.FormDefectCurlExtension
public import CoreLean.WilsonLoop.Core.ScalarDefect
public import CoreLean.WalkSmall
import CoreLean.WilsonLoop.Core.AverageStepCongr
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.FormDefectCurlSources
import CoreLean.WilsonLoop.Core.PullBackPairs
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Mean

/-!
# The average of a divergence

The average of a divergence is the divergence of the mean over the crossing bonds, up to the
curvature: `Q'(V)D*_V v = D*_{M(V)} 𝖥(V)v - 𝔢₀(v)` (Supplement, the first part of the proof of
`lem:divergence-relations`). This file states the relation on the cut-off domain of run A, for a
field which is small near this domain only.

## Main definitions and statements

* `Lattices.SeqDom.IsLocalShift.IsSmallNearCut`: the field of run B is small within ten spacings of
  the last layer around the first domain of run B.
* `MultiscaleAverages.norm_faceAverage_le`: the mean over the crossing bonds does not increase the
  supremum norm.
* `MultiscaleAverages.IsCollarExtension.exists_norm_QpStep_Ds1_sub_le`: the relation at a site of
  the cut-off domain, for an extension of the field from its collar.
* `Lattices.SeqDom.IsLocalShift.exists_restrictQp_Ds1_eq`: `χ_A Q'₁D*_U f = χ_A(D*_Ũ g + r)` with
  local bounds of `g` and `r`.

## Implementation notes

The field is arbitrary away from the domain, so the transports there need not be unitary. The form
`g` is the mean over the crossing bonds of a unitary extension of the field, cut to the blocks in
the region of smallness. The cut does not change the divergence on the domain.

## References

Supplement `lem:divergence-relations`, `def:two-local-sequences`, `prop:form-defect`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages WalkLocal WilsonLoop
  LatticePaths Blocks BlockHolonomies RelativeAverage RegularAverages BlockPaths PairConcrete
  RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

/-- The divergence of a transported form. -/
theorem Ds1_castₗ_apply_cast {n n' : ℕ} (e : n = n') (a : ℂ) (V : Config N n) (A : Form1 N n)
    (x : Site n) : Ds1 a (V.cast e) (Form1.castₗ e A) (x.cast e) = Ds1 a V A x := by
  subst e
  rfl

/-- The divergence at a site reads the bonds which start or end there. -/
theorem Ds1_congr_form_at {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) {A B : Form1 N n}
    {x : Site n} (h : ∀ μ, A μ x = B μ x) (h' : ∀ μ, A μ (x - unit _ μ) = B μ (x - unit _ μ)) :
    Ds1 a U A x = Ds1 a U B x :=
  sum_congr rfl fun μ _ ↦ by rw [Dbw, Dbw, h, h']

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- A block contains `L³` starting points of bonds which cross a given face. -/
theorem card_filter_offP_eq (h : ℕ) (κ : Fin 4) :
    #{x : Pts h | offP h x κ = h} = (2 * h + 1) ^ 3 := by
  simp only [offP_eq_iff_eq_last]
  have := Fintype.card_filter_piFinset_const_eq_of_mem (ι := Fin 4)
    (univ : Finset (Fin (2 * h + 1))) κ (mem_univ (Fin.last (2 * h)))
  simpa using this

/-- **The mean over the crossing bonds does not increase the supremum norm** (Supplement
`lem:divergence-relations`), where the transports of the block are unitary. -/
theorem norm_faceAverage_le {V : Config N (nn h m k j)} {v : Form1 N (nn h m k j)} {κ : Fin 4}
    {y : Site (nn h m k (j + 1))} {M : ℝ}
    (hV : ∀ x, (trans V (up h m k j y) h x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hv : ∀ z ∈ RegB (up h m k j y) h, ‖v κ z‖ ≤ M) : ‖faceAverage h m k j V v κ y‖ ≤ M := by
  rw [faceAverage_apply, ← Nat.cast_pow]
  refine norm_inv_smul_sum_le (by positivity) (card_filter_offP_eq h κ) fun x _ ↦ ?_
  rw [SupportCont.opNorm_Ad_unitary (hV x)]
  exact hv _ ⟨_, offP_inM h x, rfl⟩

/-- The sites within `3h + 1` of a block centre lie within `5h + 2` of the next one. -/
theorem dinf_up_le_of_dinf_up_sub_unit (hj : j < k) {y : Site (nn h m k (j + 1))} {κ : Fin 4}
    {z : Site (nn h m k j)} (hz : dinf z (up h m k j (y - unit _ κ)) ≤ 3 * h + 1) :
    dinf z (up h m k j y) ≤ 5 * h + 2 := by
  have h₁ := (dinf_up_le hj (y - unit _ κ) y).trans
    (Nat.mul_le_mul_left _ ((dinf_comm _ _).trans_le (dinf_self_sub_unit y κ)))
  exact (dinf_triangle _ (up h m k j (y - unit _ κ)) _).trans (by omega)

namespace IsCollarExtension

variable {U U' : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
  {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω : ℝ}

/-- The mean over the crossing bonds at a block in the region of smallness. -/
theorem norm_faceAverage_le (H : IsCollarExtension U U' W D Y ω)
    (hω : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * ω ≤ 1) {v : Form1 N (nn h m k j)} {κ : Fin 4}
    {y : Site (nn h m k (j + 1))} {M : ℝ}
    (hy : ∀ x, dinf x (up h m k j y) ≤ 3 * h + 1 → x ∈ Y)
    (hv : ∀ z, dinf z (up h m k j y) ≤ 3 * h + 1 → ‖v κ z‖ ≤ M) :
    ‖faceAverage h m k j U' v κ y‖ ≤ M := by
  have hB {z} (hz : z ∈ RegB (up h m k j y) h) : dinf z (up h m k j y) ≤ 3 * h + 1 :=
    dinf_le_of_mem_plaqBox_up (regB_subset_boxR _ κ hz)
  exact MultiscaleAverages.norm_faceAverage_le
    (trans_unitary (G := unitaryGauge) H.isGaugeField
      (goodAt_of_plaqBoundHS H.isGaugeField (H.plaqBound.mono (fun z hz ↦ hy z (hB hz)) le_rfl) hω))
    fun z hz ↦ hv z (hB hz)

/-- The average of the divergence at a site of `D` is the same for both fields. -/
theorem QpStep_Ds1_eq (H : IsCollarExtension U U' W D Y ω) (hn : 4 * h + 2 ≤ nn h m k j)
    {y : Site (nn h m k (j + 1))} (hy : y ∈ D) (a : ℂ) (v : Form1 N (nn h m k j)) :
    QpStep h m k j U (Ds1 a U v) y = QpStep h m k j U' (Ds1 a U' v) y := by
  rw [QpStep_congr_of_dinf_le hn H.eqOn fun x hx ↦ H.collar y hy x (hx.trans (by omega)),
    QpStep_apply, QpStep_apply]
  refine RelativeAverage.blockAvg_congr hn (fun _ _ _ _ ↦ rfl) fun z hz ↦
    sum_congr rfl fun κ _ ↦ ?_
  have hz₀ : dinf z (up h m k j y) ≤ 3 * h + 1 :=
    dinf_le_of_mem_plaqBox_up (regB_subset_boxR _ κ hz)
  have hz₁ : z - unit _ κ ∈ Y := H.mem_of_near hy hz₀
    (((dinf_comm _ _).trans_le (dinf_self_sub_unit z κ)).trans (by omega))
  have hb : U κ (z - unit _ κ) = U' κ (z - unit _ κ) := by
    refine H.eqOn (κ, _) (mem_bondsIn.2 ⟨hz₁, ?_⟩)
    rw [sub_add_cancel]
    exact H.mem_of_near hy hz₀ (by simp)
  simp only [Dbw, Config.val, Bool.false_eq_true, ite_false, hb]

/-- **The average of a divergence at a site of the cut-off domain** (Supplement, the first part of
the proof of `lem:divergence-relations`): `Q'(U)D*_U v - D*_W 𝖥(U')v` is at most `C ω |a|⁻¹ M`, for
an extension `U'` of `U` from the collar of the domain and `‖v‖ ≤ M` within `5h + 2` of the centre
of the block. -/
theorem exists_norm_QpStep_Ds1_sub_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {U U' : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
        {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω : ℝ},
      IsCollarExtension U U' W D Y ω → 0 ≤ ω → ω ≤ c →
      ∀ {v : Form1 N (nn h m k j)} {y : Site (nn h m k (j + 1))} (a : ℂ) {M : ℝ}, y ∈ D → 0 ≤ M →
      (∀ κ z, dinf z (up h m k j y) ≤ 5 * h + 2 → ‖v κ z‖ ≤ M) →
      ‖QpStep h m k j U (Ds1 a U v) y -
          Ds1 (a * (2 * h + 1 : ℕ)) W (faceAverage h m k j U' v) y‖ ≤ C * ω * ‖a‖⁻¹ * M := by
  obtain ⟨c, C, hc, hC, hb⟩ := exists_norm_Ds1_sub_le N h
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k j hj hn U U' W D Y ω H hω hωc v y a M hy hM hv
  have hnear (κ : Fin 4) {z : Site (nn h m k j)}
      (hz : dinf z (up h m k j (y - unit _ κ)) ≤ 3 * h + 1) : z ∈ Y :=
    H.collar y hy z ((dinf_up_le_of_dinf_up_sub_unit hj hz).trans (by omega))
  have key := hb hj hn H.isGaugeField (V' := W) (v := v) (y := y) a hω hωc hM
    (fun κ ↦ H.plaqBound.mono (fun z hz ↦ hnear κ (dinf_le_of_mem_plaqBox_up hz)) le_rfl)
    (fun κ ↦ H.average _ (fun z hz ↦ hnear κ hz) κ)
    fun κ z hz ↦ hv κ z (dinf_up_le_of_dinf_up_sub_unit hj (dinf_le_of_mem_plaqBox_up hz))
  rw [H.QpStep_Ds1_eq (by omega) hy, norm_sub_rev]
  refine (congrArg norm ?_).trans_le key
  have hs := congrFun (map_sub (Ds1L (a * (2 * h + 1 : ℕ)) W) (Qstep h m k j U' v)
    (faceAverage h m k j U' v)) y
  simp only [Ds1L_apply, Pi.sub_apply] at hs
  rw [hs]
  abel

/-- **The average of a divergence is a divergence** (Supplement, the first part of the proof of
`lem:divergence-relations`), for a field which is small near `D` only: there is a form `g` with
`Q'(U)D*_U v = D*_W g` on `D`, up to `C ω |a|⁻¹ sup ‖v‖`, and `‖g‖ ≤ sup ‖v‖` everywhere. The
suprema are within `5h + 2` of the centre of the block. -/
theorem exists_divergence_form (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {U U' : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
        {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω : ℝ},
      IsCollarExtension U U' W D Y ω → 0 ≤ ω → ω ≤ c →
      ∀ (v : Form1 N (nn h m k j)) (a : ℂ), ∃ g : Form1 N (nn h m k (j + 1)),
        ∀ (y : Site (nn h m k (j + 1))) (M : ℝ), 0 ≤ M →
          (∀ κ z, dinf z (up h m k j y) ≤ 5 * h + 2 → ‖v κ z‖ ≤ M) →
          (∀ κ, ‖g κ y‖ ≤ M) ∧ (y ∈ D →
            ‖QpStep h m k j U (Ds1 a U v) y - Ds1 (a * (2 * h + 1 : ℕ)) W g y‖ ≤
              C * ω * ‖a‖⁻¹ * M) := by
  classical
  obtain ⟨c, C, hc, hC, hb⟩ := exists_norm_QpStep_Ds1_sub_le N h
  set K : ℝ := 4096 * Real.sqrt N * (2 * h + 1) ^ 2
  have hK : 0 ≤ K := by positivity
  refine ⟨min c (1 / (K + 1)), C, by positivity, hC, ?_⟩
  intro m k j hj hn U U' W D Y ω H hω hωc v a
  have hωK : K * ω ≤ 1 := by
    have := hωc.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- the mean over the crossing bonds, cut to the blocks in the region of smallness
  let near (y : Site (nn h m k (j + 1))) : Prop := ∀ x, dinf x (up h m k j y) ≤ 3 * h + 1 → x ∈ Y
  refine ⟨fun κ y ↦ if near y then faceAverage h m k j U' v κ y else 0,
    fun y M hM hv ↦ ⟨fun κ ↦ ?_, fun hy ↦ ?_⟩⟩
  · dsimp only
    split_ifs with hy
    · exact H.norm_faceAverage_le hωK hy fun z hz ↦ hv κ z (hz.trans (by omega))
    · rwa [norm_zero]
  have h₀ : near y := fun z hz ↦ H.collar y hy z (hz.trans (by omega))
  have h₁ (κ : Fin 4) : near (y - unit _ κ) := fun z hz ↦
    H.collar y hy z ((dinf_up_le_of_dinf_up_sub_unit hj hz).trans (by omega))
  rw [Ds1_congr_form_at (B := faceAverage h m k j U' v) _ _ (fun κ ↦ ite_eq_left h₀)
    fun κ ↦ ite_eq_left (h₁ κ)]
  exact hb hj hn H hω (hωc.trans (min_le_left _ _)) a hy hM hv

end IsCollarExtension

end MultiscaleAverages

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift)

/-- **The field of run B is small near the cut-off domain of run A** (Supplement
`def:two-local-sequences`(iii)): it is small with the number `α` at the scale `j` on a set which
contains the sites within ten spacings `a_{j+1}` of the first domain of run B, with `j` and `a_j` in
the indices of run B, and every lattice of run B is large enough for the averages. Nothing is
assumed of the field away from the domain. -/
structure IsSmallNearCut (G : GaugeGroup N) (U : Config N (SequenceAverages.N0 s.fine)) (j : ℕ)
    (α : ℝ) : Prop where
  one_le : 1 ≤ j
  four_le : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT (S.k + 1) l
  small : ∃ Q, SmallOn G s.fine j Q U α 0 ∧
    ∀ x ∈ s.E, ∀ z, dist (s.fine.ef z) x ≤ 10 * sp S.L s.fine.k (j + 1) → z ∈ Q

variable {s} in
/-- The condition is monotone in the number `α`. -/
theorem IsSmallNearCut.mono {G : GaugeGroup N} {U : Config N (SequenceAverages.N0 s.fine)} {j : ℕ}
    {α α' : ℝ} (hU : s.IsSmallNearCut G U j α) (hα : α ≤ α') : s.IsSmallNearCut G U j α' := by
  obtain ⟨Q, ⟨U₀, A'', A, v, hv, hA, hA'', h₁, h₂, h₃, h₄⟩, hQ⟩ := hU.small
  exact ⟨hU.one_le, hU.four_le, Q, ⟨U₀, A'', A, v, hv, hA, hA'', h₁, h₂,
    fun μ x hx hx' ↦ (h₃ μ x hx hx').imp_left (·.trans hα),
    fun μ ν x hx hν hμ hμν ↦ (h₄ μ ν x hx hν hμ hμν).imp_left (·.trans hα)⟩, hQ⟩

/-- The sites read by the divergence of the average at a site of run A lie within `3a₀` of it. -/
theorem dist_ef_cast_le_of_dinf_up {w : Site (nn (hS S) S.mT (S.k + 1) 1)}
    {z : Site (SequenceAverages.N0 s.fine)}
    (hz : dinf z (up (hS S) S.mT (S.k + 1) 0 w) ≤ 5 * hS S + 2) :
    dist (s.fine.ef z) (S.ef (w.cast (nn_succ_succ (hS S) S.mT S.k 0))) ≤
      3 * sp S.L S.k 0 := by
  have h₁ : (dinf z (up (hS S) S.mT (S.k + 1) 0 w) : ℝ) ≤ 3 * S.L := by
    rw [L_eq S]
    exact_mod_cast hz.trans (by omega)
  have h₂ : sp S.L S.k 0 = S.L * a0 s.fine := by
    rw [L_mul_a0_fine, sp, pow_zero, one_mul]
  rw [s.dist_fine_ef_ef_cast, h₂, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁ (a0_pos _).le

/-- **The average of a divergence on the cut-off domain** (Supplement, the first part of the proof
of `lem:divergence-relations`; the source uses it for `prop:form-defect`). If the field `U` of run B
is small near the cut, then for every one-form `f` of run B there are a one-form `g` and a zero-form
`r` of run A with `χ_A Q'₁D*_U f = χ_A(D*_Ũ g + r)`. If `‖f‖ ≤ M` within `3a₀` of a site `x`, with
the spacing `a₀` of run A, then `‖g(x)‖ ≤ C M` and `‖r(x)‖ ≤ C a_j⁻¹ M`, with `a_j` in the indices
of run B. The threshold and `C` depend on `N` and `L = 2h + 1` only. -/
theorem exists_restrictQp_Ds1_eq [NeZero N] (h : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (S : SeqDom), hS S = h → ∀ (s : S.IsLocalShift) (G : GaugeGroup N) (j : ℕ)
      (U : Config N (SequenceAverages.N0 s.fine)), s.IsSmallNearCut G U j c →
    ∀ f : Form1 N (SequenceAverages.N0 s.fine),
    ∃ (g : Form1 N (SequenceAverages.N0 S)) (r : Form0 N (SequenceAverages.N0 S)),
      s.restrictQp U (Ds1 (aC s.fine) U f) =
        s.dir.indicator ((Ds1 (aC S) (firstAverage (fun _ ↦ True) logM U) g :
          Form0 N (SequenceAverages.N0 S)) + r) ∧
      ∀ x, ∀ M : ℝ, 0 ≤ M →
        (∀ μ z, dist (s.fine.ef z) (S.ef x) ≤ 3 * sp S.L S.k 0 → ‖f μ z‖ ≤ M) →
        (∀ μ, ‖g μ x‖ ≤ C * M) ∧ ‖r x‖ ≤ C * (sp S.L s.fine.k j)⁻¹ * M := by
  obtain ⟨c₀, C, hc₀, hC, hb⟩ := IsCollarExtension.exists_divergence_form N h
  refine ⟨min 1 (c₀ / 6), 1 + 6 * C, by positivity, by positivity, ?_⟩
  intro S hS' s G j U hU f
  subst hS'
  set α := min 1 (c₀ / 6)
  have hα : 0 < α := by positivity
  have hα₁ : α ≤ 1 := min_le_left ..
  have hp : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hsp : 0 < sp S.L s.fine.k j := Lattices.sp_pos S.Lpos j
  obtain ⟨Q, hs, hQ⟩ := hU.small
  obtain ⟨U', Y, -, H⟩ := s.exists_isCollarExtension hU.one_le (hα₁.trans one_le_two) hs hQ
  set ω : ℝ := 6 * α / ((S.L : ℝ) ^ j) ^ 2
  have hω : 0 ≤ ω := by positivity
  have hωc : ω ≤ c₀ := (div_le_self (by positivity) (one_le_pow₀ hp)).trans
    (by linarith [min_le_right 1 (c₀ / 6)])
  have hωa : ω * ‖aC s.fine‖⁻¹ ≤ 6 * (sp S.L s.fine.k j)⁻¹ := by
    have hη : 0 < eta S.L s.fine.k := eta_pos S.Lpos
    have h₁ : ω ≤ 6 * ((S.L : ℝ) ^ j)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact div_le_div₀ (by norm_num) (by linarith) (by positivity) (le_self_pow₀ hp two_ne_zero)
    rw [show ‖aC s.fine‖ = eta S.L s.fine.k by
      rw [aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos _).le], sp, mul_inv, ← mul_assoc]
    gcongr
  obtain ⟨g, hg⟩ := hb (m := S.mT) (Nat.succ_pos S.k) (hU.four_le 0) H hω hωc f (aC s.fine)
  let e := nn_succ_succ (hS S) S.mT S.k 0
  let q : Form0 N (SequenceAverages.N0 S) := firstQp U (Ds1 (aC s.fine) U f)
  let d : Form0 N (SequenceAverages.N0 S) :=
    Ds1 (aC S) (firstAverage (fun _ ↦ True) logM U) (Form1.castₗ e g)
  refine ⟨Form1.castₗ e g, s.dir.indicator (q - d), ?_, fun x M hM hf ↦ ?_⟩
  · change s.dir.indicator q = s.dir.indicator (d + s.dir.indicator (q - d))
    refine Set.indicator_congr fun x hx ↦ ?_
    rw [Pi.add_apply, Set.indicator_of_mem hx, Pi.sub_apply, add_sub_cancel]
  obtain ⟨w, rfl⟩ := (Site.castEquiv e).surjective x
  rw [Site.castEquiv_apply] at hf ⊢
  obtain ⟨hg₁, hg₂⟩ := hg w M hM fun μ z hz ↦ hf μ z (s.dist_ef_cast_le_of_dinf_up hz)
  have hMC : 0 ≤ C * M := mul_nonneg hC hM
  refine ⟨fun μ ↦ ?_, ?_⟩
  · have h₁ : Form1.castₗ e g μ (w.cast e) = g μ w := Form1.cast_apply_cast e g μ w
    rw [h₁]
    linarith [hg₁ μ]
  by_cases hx : w.cast e ∈ s.dir
  swap
  · rw [Set.indicator_of_notMem hx, norm_zero]
    positivity
  have hr : s.dir.indicator (q - d) (w.cast e) =
      QpStep (hS S) S.mT (S.k + 1) 0 U (Ds1 (aC s.fine) U f) w -
        Ds1 (aC s.fine * (2 * hS S + 1 : ℕ)) (Mcfg (hS S) S.mT (S.k + 1) (fun _ ↦ True) logM 0 U)
          g w := by
    rw [Set.indicator_of_mem hx, ← Ds1_castₗ_apply_cast e, mul_comm, ← s.aC_eq_mul_aC_fine]
    exact congrArg (· - _) (Form0.castₗ_apply_cast _ _ _)
  rw [hr]
  calc _ ≤ C * (ω * ‖aC s.fine‖⁻¹) * M := (hg₂ hx).trans_eq (by ring)
    _ ≤ C * (6 * (sp S.L s.fine.k j)⁻¹) * M := by gcongr
    _ ≤ (1 + 6 * C) * (sp S.L s.fine.k j)⁻¹ * M := by
        have : 0 ≤ (sp S.L s.fine.k j)⁻¹ * M := by positivity
        linarith

end Lattices.SeqDom.IsLocalShift

end CoreLean
