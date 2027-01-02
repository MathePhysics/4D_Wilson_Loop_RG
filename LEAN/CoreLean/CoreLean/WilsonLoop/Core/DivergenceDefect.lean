module

public import CoreLean.WilsonLoop.Core.AverageDivergence
public import CoreLean.WilsonLoop.Core.FormDefect
import CoreLean.StepPartsReal
import CoreLean.UnitLatticeIIIProof
import CoreLean.WilsonLoop.Core.AverageDomain
import CoreLean.WilsonLoop.Core.ComplexAverageUnitary
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.L1Dist
import CoreLean.WilsonLoop.Core.LocalCubeMargin
import CoreLean.WilsonLoop.Core.PullBackPairs
import CoreLean.WilsonLoop.Core.TwoRunFields

/-!
# The defect of the divergence on shared blocks

## Main statements

* `HasDivergenceDefect` bounds the difference between the divergence of the cut
  average and the average of the divergence by the local shell norm on the same block.
* `onLocalCubes_isSmallNearCut`: on the local cubes the field is small near the cut.
* `exists_hasDivergenceDefect` gives this estimate uniformly on local cubes.

## Implementation notes

The coefficients of the line correction annihilate constants. Subtracting the gradient
at the centre leaves a Hölder difference and a curvature error. At cut bonds the shell
weight is one and the face mean alone suffices.

## References

Supplement `lem:divergence-relations`, `prop:form-defect` (gauge-fixing part).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages WalkLocal WilsonLoop
  LatticePaths Blocks BlockHolonomies RelativeAverage RegularAverages BlockPaths PairConcrete
  RetainedUnit Transports ConcretePairing SFBounds SmallFieldBlocks SmallFieldDecay
  RetainedSmallField AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

namespace MultiscaleAverages

variable {h m k j : ℕ}

local notation "F" => nn h m k j
local notation "B" => nn h m k (j + 1)
local notation "L" => (2 * h + 1 : ℕ)
local notation "box" y:arg κ:arg => boxR (up h m k j y) (loD h) (hiD h κ κ)

/-- The line correction of Supplement `lem:divergence-relations` annihilates constants.
Interchange the position of a bond and the crossing position on its line. -/
theorem sum_lineCoeff_smul_const (κ : Fin 4) (y : Site B) (X : Mat) :
    ∑ z : Site F, lineCoeff κ y z • X = 0 := by
  let P := (univ : Finset (Pts h)) ×ˢ range (2 * h + 1)
  let swap (p : Pts h × ℕ) : Pts h × ℕ :=
    (Function.update p.1 κ ⟨2 * h - p.2, by omega⟩, 2 * h - p.1 κ)
  have hm (p) (_ : p ∈ P) : swap p ∈ P :=
    mem_product.2 ⟨mem_univ _, mem_range.2 (by dsimp [swap]; omega)⟩
  have hi (p) (hp : p ∈ P) : swap (swap p) = p := by
    have ht := mem_range.1 (mem_product.1 hp).2
    have := (p.1 κ).isLt
    apply Prod.ext
    · funext μ
      by_cases e : μ = κ
      · subst μ
        apply Fin.ext
        simp only [swap, Function.update_self]
        omega
      · simp [swap, e]
    · simp only [swap, Function.update_self]
      omega
  rw [sum_lineCoeff_smul κ y (fun _ ↦ X), sum_sub_distrib]
  refine (congrArg (_ • ·) ?_).trans (smul_zero _)
  apply sub_eq_zero.mpr
  refine sum_nbij' swap swap hm hm hi hi fun p hp ↦ ?_
  have := mem_range.1 (mem_product.1 hp).2
  simp only [swap, Function.update_self, Nat.sub_sub_self (show p.2 ≤ 2 * h by omega)]

/-- The line correction of Supplement `lem:divergence-relations` is controlled by
oscillation about any fixed value on the box. -/
theorem norm_sum_lineCoeff_smul_le {κ : Fin 4} {y : Site B} {f : Form0 N F}
    {X : Mat} {K : ℝ} (hK : 0 ≤ K) (hf : ∀ z ∈ box y κ, ‖f z - X‖ ≤ K) :
    ‖∑ z, lineCoeff κ y z • f z‖ ≤ L * K := by
  rw [← sub_zero (∑ z, lineCoeff κ y z • f z), ← sum_lineCoeff_smul_const κ y X,
    ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun z ↦ ‖lineCoeff κ y z‖ * K) fun z _ ↦ ?_).trans ?_
  · rw [← smul_sub, norm_smul]
    by_cases hz : lineCoeff κ y z = 0
    · simp [hz]
    obtain ⟨p, i, hi, rfl⟩ := exists_of_lineCoeff_ne_zero hz
    exact mul_le_mul_of_nonneg_left
      (hf _ (ofs_mem_boxR (offP_inM h p) (by omega))) (norm_nonneg _)
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_norm_lineCoeff_le κ y) hK

/-- The line term of Supplement `lem:divergence-relations` for one component of a
gradient, with a bound on its oscillation along shortest paths from the centre. -/
theorem norm_sum_lineCoeff_Ad_le [NeZero N] (hn : 16 * h + 5 ≤ F)
    {V : Config N F} (hV : V.IsGaugeField) {κ : Fin 4} {y : Site B}
    {ω M K : ℝ} (hω : 0 ≤ ω) (hM : 0 ≤ M) (hK : 0 ≤ K) (hP : PlaqBoundHS V (box y κ) ω)
    {f : Form0 N F} (hf : ∀ z ∈ box y κ, ‖f z‖ ≤ M)
    (hosc : ∀ z ∈ box y κ, up h m k j y ≠ z → ∀ γ, IsShortest (up h m k j y) z γ →
      ‖Ad (V.hol γ) (f z) - f (up h m k j y)‖ ≤ K) :
    ‖∑ z, lineCoeff κ y z • Ad (uG V (up h m k j y) h z) (f z)‖ ≤
      L * (K + 16 * L * (8 * h + 2 : ℕ) * Real.sqrt N * ω * M) := by
  let x := up h m k j y
  have hx : x ∈ box y κ := regB_subset_boxR _ κ
    ⟨0, AxialReference.inM_zero _, (ofs_zero _).symm⟩
  refine norm_sum_lineCoeff_smul_le (X := f x) (by positivity) fun z hz ↦ ?_
  rcases eq_or_ne x z with rfl | hne
  · rw [uG_base V (by omega), Ad_one, sub_self, norm_zero]
    positivity
  obtain ⟨γ, hγ⟩ := exists_shortest x z
  have ht := norm_Ad_inv_uG_mul_uG_sub_le hn hV hω hP hx hz hγ (hosc z hz hne γ hγ)
  dsimp only [x] at ht
  rw [uG_base V (by omega), _root_.inv_one, one_mul] at ht
  refine ht.trans (add_le_add_right ?_ _)
  have hd : (d1 x z : ℝ) ≤ 8 * L := by
    have := dinf_le_of_mem_plaqBox hx hz
    exact_mod_cast (d1_le_four_dinf x z).trans (by omega)
  calc _ ≤ 2 * (8 * L * ((8 * h + 2 : ℕ) * (Real.sqrt N * ω))) * M := by
          gcongr
          exact hf z hz
    _ = _ := by ring

/-- The correction on a single bond in Supplement `prop:form-defect`. At a cut bond
the value bound suffices. Elsewhere use oscillation at the shell weight `w`. -/
theorem exists_norm_restrictOn_Qstep_sub_faceAverage_le (N h : ℕ) [NeZero N] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {m k j : ℕ}, j < k → 16 * h + 5 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)}, V.IsGaugeField → ∀ {D : Set (Site (nn h m k (j + 1)))}
        {A : Form1 N (nn h m k j)} {y : Site (nn h m k (j + 1))} {κ : Fin 4}
        {a : ℂ} {ω M w : ℝ} {n : ℕ},
      a ≠ 0 → 0 ≤ ω → ω ≤ c → 0 ≤ M → 0 ≤ w →
      ω * ((2 * h + 1 : ℕ) : ℝ) ^ n ≤ 6 * (2 * h + 1 : ℕ) * w →
      PlaqBoundHS V (boxR (up h m k j y) (loD h) (hiD h κ κ)) ω →
      (∀ ρ, ∀ z ∈ boxR (up h m k j y) (loD h) (hiD h κ κ),
        ‖A ρ z‖ ≤ ((2 * h + 1 : ℕ) : ℝ) ^ n * ‖a‖ * M) →
      (∀ z ∈ boxR (up h m k j y) (loD h) (hiD h κ κ), ‖Dfw a V κ (A κ) z‖ ≤ M) →
      (n ≤ 1 ∧ w = 1 ∨ (κ, y) ∈ Form1.bondsIn (· ∈ D) ∧
        ∀ z ∈ boxR (up h m k j y) (loD h) (hiD h κ κ), up h m k j y ≠ z →
          ∀ γ, IsShortest (up h m k j y) z γ →
          ‖Ad (V.hol γ) (Dfw a V κ (A κ) z) - Dfw a V κ (A κ) (up h m k j y)‖ ≤
            8 * w * M) →
      ‖(Form1.restrictOn (· ∈ D) (Qstep h m k j V A) - faceAverage h m k j V A) κ y‖ ≤
        C * ‖a‖ * w * M := by
  obtain ⟨c, C, hc, hC, hQ⟩ := exists_norm_Qstep_sub_faceAverage_sub_le N h
  obtain ⟨c', hc', hsmall⟩ := exists_axialGauge_threshold N h one_pos
  let l : ℝ := (2 * h + 1 : ℕ)
  let R : ℝ := 16 * l * (8 * h + 2 : ℕ) * Real.sqrt N
  have hl : 1 ≤ l := by unfold l; exact_mod_cast Nat.succ_pos (2 * h)
  have hR : 0 ≤ R := by unfold R; positivity
  let K := l * (8 + R * (6 * l)) + C * (6 * l)
  have hlK : l ≤ K := by
    have : 1 ≤ 8 + R * (6 * l) := by linarith [show 0 ≤ R * (6 * l) by positivity]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (by positivity) this) (by positivity)
  refine ⟨min c c', K, by positivity, lt_of_lt_of_le (by positivity) hlK, ?_⟩
  intro m k j hj hn V hV D A y κ a ω M w n ha hω hcω hM hw hwω hp hv hg hs
  obtain ⟨hc₁, hc₂⟩ := le_min_iff.mp hcω
  have h₀ := (hsmall ω hω hc₂).2
  rw [Pi.sub_apply, Pi.sub_apply]
  by_cases hb : (κ, y) ∈ Form1.bondsIn (· ∈ D)
  swap
  · obtain ⟨hn', rfl⟩ := hs.resolve_right fun hh ↦ hb hh.1
    rw [Form1.restrictOn_apply_of_notMem _ hb, zero_sub, norm_neg, mul_one]
    refine (norm_faceAverage_le
      (trans_unitary (G := unitaryGauge) hV (goodAt_of_plaqBoundHS hV
        (hp.mono (regB_subset_boxR _ κ) le_rfl) h₀))
      (fun z hz ↦ hv κ z (regB_subset_boxR _ κ hz))).trans ?_
    have : l ^ n ≤ K := (pow_le_pow_right₀ hl hn').trans (by rwa [pow_one])
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (norm_nonneg _)) hM
  rw [Form1.restrictOn_apply_of_mem _ hb]
  have herr := hQ hj (by omega) hV (v := A) ha hω hc₁ (M := l ^ n * ‖a‖ * M) (by positivity) hp
    (fun ρ z hz _ ↦ hv ρ z hz)
  have hline := norm_sum_lineCoeff_Ad_le hn hV hω hM (K := 8 * w * M) (by positivity) hp hg
    (fun z hz hne γ hγ ↦ by
      rcases hs with ⟨-, rfl⟩ | ⟨-, hosc⟩
      · have hx := hg _ (regB_subset_boxR _ κ
          ⟨0, AxialReference.inM_zero _, (ofs_zero _).symm⟩)
        refine (norm_sub_le _ _).trans ?_
        rw [SupportCont.opNorm_Ad_unitary (hol_isU hV γ)]
        linarith [hg z hz]
      · exact hosc z hz hne γ hγ)
  simp only [Pi.sub_apply, mul_smul, ← smul_sum] at herr
  have ht := mul_le_mul_of_nonneg_left hline (norm_nonneg a)
  rw [← norm_smul] at ht
  refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add ht herr).trans ?_)
  have hω' : ω ≤ 6 * l * w := (le_mul_of_one_le_right hω (one_le_pow₀ hl)).trans hwω
  calc _ = (l * (8 * w + R * ω) + C * (ω * l ^ n)) * ‖a‖ * M := by
            dsimp [R, l]
            ring
    _ ≤ (l * (8 * w + R * (6 * l * w)) + C * (6 * l * w)) * ‖a‖ * M := by gcongr
    _ = _ := by unfold K; ring

/-- The divergence reads only the eight incident bonds, with unitary transport
on the incoming bonds (Supplement `lem:divergence-relations`). -/
theorem norm_Ds1_le_of_incident {r : ℕ} [NeZero r] {W : Config N r} {y : Site r}
    {g : Form1 N r} {M : ℝ} (a : ℂ)
    (hu : ∀ κ, IsU (W κ (y - unit _ κ))) (hf : ∀ κ, ‖g κ y‖ ≤ M)
    (hb : ∀ κ, ‖g κ (y - unit _ κ)‖ ≤ M) :
    ‖Ds1 a W g y‖ ≤ 8 * ‖a‖⁻¹ * M := by
  refine (norm_sum_le_of_le _ (n := fun _ ↦ ‖a‖⁻¹ * (M + M)) fun κ _ ↦ ?_).trans_eq ?_
  · rw [Dbw, norm_smul, norm_inv]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ (hf κ)))
      (by positivity)
    simp only [Config.val, Bool.false_eq_true, ite_false]
    rw [SupportCont.opNorm_Ad_unitary (hu κ).inv]
    exact hb κ
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

namespace IsCollarExtension

/-- The divergence error at a retained site, Supplement `prop:form-defect`.
Only the boxes of the incident bonds are read. -/
theorem exists_norm_Ds1_restrictOn_sub_le (N h : ℕ) [NeZero N] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {m k j : ℕ}, j < k → 16 * h + 5 ≤ nn h m k j →
      ∀ {U V : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
        {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))}
        {ω : ℝ}, IsCollarExtension U V W D Y ω → 0 ≤ ω → ω ≤ c →
      ∀ {A : Form1 N (nn h m k j)} {y : Site (nn h m k (j + 1))} {a : ℂ} {M w : ℝ} {n : ℕ},
      y ∈ D → a ≠ 0 → 0 ≤ M → 0 ≤ w → ω * ((2 * h + 1 : ℕ) : ℝ) ^ n ≤ 6 * (2 * h + 1 : ℕ) * w →
      (∀ ρ z, dinf z (up h m k j y) ≤ 4 * h + 1 → ‖A ρ z‖ ≤ ((2 * h + 1 : ℕ) : ℝ) ^ n * ‖a‖ * M) →
      (∀ q z, dinf z (up h m k j y) ≤ 4 * h + 1 → ‖gradU a U A q z‖ ≤ M) →
      (n ≤ 1 ∧ w = 1 ∨ (∀ t, dinf (up h m k j t) (up h m k j y) ≤ 8 * (2 * h + 1 : ℕ) → t ∈ D) ∧
        ∀ x z, dinf x (up h m k j y) ≤ 4 * h + 1 → dinf z (up h m k j y) ≤ 4 * h + 1 →
          x ≠ z → dinf z x ≤ 2 * (2 * h + 1 : ℕ) → ∀ γ, IsShortest x z γ → ∀ q,
          ‖Ad (U.hol γ) (gradU a U A q z) - gradU a U A q x‖ ≤ 8 * w * M) →
      ‖Ds1 (a * (2 * h + 1 : ℕ)) W (Form1.restrictOn (· ∈ D) (Qstep h m k j U A)) y -
        QpStep h m k j U (Ds1 a U A) y‖ ≤ C * w * M := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hD⟩ := exists_norm_Ds1_sub_le N h
  obtain ⟨c₂, C₂, hc₂, hC₂, hQ⟩ := exists_norm_restrictOn_Qstep_sub_faceAverage_le N h
  obtain ⟨c₃, hc₃, hsmall⟩ := exists_axialGauge_threshold N h one_pos
  let l : ℝ := (2 * h + 1 : ℕ)
  refine ⟨min c₁ (min c₂ c₃), 8 * C₂ + C₁ * (6 * l), by positivity, by positivity, ?_⟩
  intro m k j hj hn U V W D Y ω H hω hc A y a M w n hy ha hM hw hwω hv hg hs
  simp only [le_min_iff] at hc
  have h₀ := (hsmall ω hω hc.2.2).2
  let u := up h m k j
  -- Both endpoints of an incident bond have their centres in its box.
  have hself (x : Site (nn h m k (j + 1))) : u x ∈ RegB (u x) h :=
    ⟨0, AxialReference.inM_zero _, (ofs_zero _).symm⟩
  have hplus (x) (κ : Fin 4) : u (x + unit _ κ) ∈ boxR (u x) (loD h) (hiD h κ κ) := by
    have ht := regB_cPlus_subset_boxR (h := h) (u x) κ
    rw [MultiscaleAverages.cPlus_up hj] at ht
    exact ht (hself _)
  have hin (κ : Fin 4) : u y ∈ boxR (u (y - unit _ κ)) (loD h) (hiD h κ κ) := by
    have ht := hplus (y - unit _ κ) κ
    rw [sub_add_cancel] at ht
    exact ht
  have hnear {t κ} (ht : u y ∈ boxR (u t) (loD h) (hiD h κ κ)) :
      dinf (u t) (u y) ≤ 8 * (2 * h + 1) :=
    (dinf_comm _ _).trans_le ((dinf_le_of_mem_plaqBox_up ht).trans (by omega))
  have hp {t κ} (ht : u y ∈ boxR (u t) (loD h) (hiD h κ κ)) :=
    H.plaqBound_box hy (x := u y) (by simp [u]) (hnear ht) κ κ
  have hav (κ) := H.average_near hy (x := u y) (by simp [u]) (hnear (hin κ)) κ
  have hu (κ) : IsU (W κ (y - unit _ κ)) := by
    rw [hav]
    refine avgM_mem_unitaryGroup H.isGaugeField (loopsGood_of_plaqBoundHS H.isGaugeField
      ((hp (hin κ)).mono (Set.union_subset (regB_subset_boxR _ κ)
        (regB_cPlus_subset_boxR _ κ)) le_rfl) ?_)
    linarith
  let b := a * ((2 * h + 1 : ℕ) : ℂ)
  let Q := Qstep h m k j V A
  let T := faceAverage h m k j V A
  let R := Form1.restrictOn (· ∈ D) Q
  -- Transfer the gradient and its shortest-path comparisons inside this box.
  have hb {t κ} (ht : u y ∈ boxR (u t) (loD h) (hiD h κ κ)) :
      ‖(R - T) κ t‖ ≤ C₂ * ‖a‖ * w * M := by
    have hd {z} (hz : z ∈ boxR (u t) (loD h) (hiD h κ κ)) :=
      dinf_le_four_mul_add_one_of_mem_plaqBox hz ht
    have he {z} (hz : z ∈ boxR (u t) (loD h) (hiD h κ κ)) :=
      H.gradU_eq hy (x := u y) (by simp [u]) ((hd hz).trans (by omega)) a A (κ, κ)
    refine hQ hj hn H.isGaugeField ha hω hc.2.1 hM hw hwω (hp ht)
      (fun ρ z hz ↦ hv ρ z (hd hz)) (fun z hz ↦
        (congrArg norm (he hz).symm).trans_le (hg (κ, κ) z (hd hz))) ?_
    rcases hs with hs | ⟨hi, hosc⟩
    · exact .inl hs
    have hx := regB_subset_boxR (h := h) (u t) κ (hself t)
    refine .inr ⟨⟨hi t (hnear ht), hi _ ((hd (hplus t κ)).trans (by omega))⟩, ?_⟩
    intro z hz hne γ hγ
    have hK (σ : Fin 4) : hiD h κ κ σ - loD h σ ≤ (4 * h + 1 : ℕ) := by
      simp only [hiD, loD]
      split_ifs <;> push_cast <;> omega
    have hY {v} (hv : v ∈ boxR (u t) (loD h) (hiD h κ κ)) :=
      H.collar y hy v ((hd hv).trans (by omega))
    have hol : U.hol γ = V.hol γ := Config.hol_congr H.eqOn fun e he ↦
      (hγ.mem_boxR hK (by omega) hx hz e he).imp hY hY
    have eq := hosc _ _ (hd hx) (hd hz) hne (dinf_le_of_mem_plaqBox hz hx) γ hγ (κ, κ)
    rw [hol, he hz, he hx] at eq
    exact eq
  -- Split off the divergence of the cut average minus the face mean.
  have hb' := norm_Ds1_le_of_incident (g := R - T) b hu
    (fun κ ↦ hb (regB_subset_boxR _ κ (hself y))) (fun κ ↦ hb (hin κ))
  have herr := hD hj (by omega) H.isGaugeField (V' := W) (v := A) (y := y) a hω hc.1
    (M := l ^ n * ‖a‖ * M) (by positivity) (fun κ ↦ hp (hin κ)) hav
    fun κ z hz ↦ hv κ z (dinf_le_four_mul_add_one_of_mem_plaqBox hz (hin κ))
  rw [restrictOn_Qstep_congr (fun t ht x hx ↦ H.collar t ht x (hx.trans (by omega)))
    (by omega) H.eqOn, H.QpStep_Ds1_eq (by omega) hy]
  have hsub (X) : Ds1 b W (X - T) y = Ds1 b W X y - Ds1 b W T y :=
    congrFun (map_sub (Ds1L b W) X T) y
  have heq : Ds1 b W R y - QpStep h m k j V (Ds1 a V A) y =
      Ds1 b W (R - T) y + (Ds1 b W Q y - QpStep h m k j V (Ds1 a V A) y -
        Ds1 b W (Q - T) y) := by
    rw [hsub, hsub]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add hb' herr).trans ?_)
  have hl : 1 ≤ l := by unfold l; exact_mod_cast Nat.succ_pos (2 * h)
  have hab : ‖b‖⁻¹ ≤ ‖a‖⁻¹ := by
    rw [show ‖b‖ = ‖a‖ * l by unfold b l; rw [norm_mul, Complex.norm_natCast]]
    exact inv_anti₀ (norm_pos_iff.mpr ha) (le_mul_of_one_le_right (norm_nonneg _) hl)
  calc _ ≤ 8 * ‖a‖⁻¹ * (C₂ * ‖a‖ * w * M) + C₁ * (6 * l * w) * M := by
            refine add_le_add (by gcongr) ?_
            rw [show C₁ * ω * ‖a‖⁻¹ * (l ^ n * ‖a‖ * M) = C₁ * (ω * l ^ n) * M by
              field_simp]
            gcongr
    _ = _ := by field_simp

end IsCollarExtension

end MultiscaleAverages

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift)

/-- The divergence error in the gauge-fixing part of Supplement `prop:form-defect`,
on the sites of each shared block, including the cut at the first shell. -/
def HasDivergenceDefect (U : Config N (SequenceAverages.N0 s.fine)) (β C : ℝ) : Prop :=
  ∀ (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq),
    ∀ x ∈ s.sharedSites w,
    ‖Ds1 (aC S) (firstAverage (fun _ ↦ True) logM U) (s.restrictQ U A) x -
        firstQp U (Ds1 (aC s.fine) U A) x‖ ≤
      C * shellWeight S.L β (s.formShell w) * localFormNorm s.fine U β A w

local notation "e₀" => nn_succ_succ (hS S) S.mT S.k 0

/-- A shared site lies in the cut and its block centre on the finer lattice
lies in the same determining block (Supplement `def:two-local-sequences`). -/
theorem mem_dir_and_up_mem_fineSites {w : detB s.fine.toDomSeq}
    {x : Site (nn (hS S) S.mT (S.k + 1) 1)} (hx : x.cast e₀ ∈ s.sharedSites w) :
    x.cast e₀ ∈ s.dir ∧ up (hS S) S.mT (S.k + 1) 0 x ∈ s.fineSites w := by
  obtain ⟨y, hy, hw, hx⟩ := hx
  obtain ⟨hy', hd⟩ := (mem_BD S).mp hy
  obtain ⟨v, hv, hscale, -⟩ := s.exists_fine_center ⟨y, hy⟩
  have hsc : s.fine.toDomSeq.sc w = S.toDomSeq.sc y + 1 := by
    have he : s.fine.toDomSeq.sc w = s.fine.toDomSeq.sc v := by
      rw [s.fine.sc_eq, s.fine.sc_eq, hv, hw]
    change (s.fine.toDomSeq.sc v : ℤ) - 1 = S.toDomSeq.sc y at hscale
    omega
  refine ⟨hd _ hx, (mem_Blk_iff s.fine (s.fine.toDomSeq.sc_le w)
    ((s.fine.mem_detB_iff_inLat _).mp w.2) _).mpr (s.fine.mem_Δy.mpr ⟨?_, s.fine.ef_mem_TL0 _⟩)⟩
  have hz := (S.mem_Δy.mp ((mem_Blk_iff S (S.toDomSeq.sc_le y)
    ((S.mem_detB_iff_inLat _).mp hy') _).mp hx)).1
  change s.fine.ef _ ∈ Δ S.L (S.k + 1) S.mT (s.fine.toDomSeq.sc w) (s.fine.ef w)
  rw [s.ef_up, ← hw, hsc, Δ, S.sp_shift]
  exact hz

/-- The divergence of a form cut to a domain, in the coordinates before a site cast. -/
private theorem Ds1_restrictOn_cast {r n : ℕ} [NeZero r] [NeZero n] (e : r = n)
    (a : ℂ) (W : Config N r) (D : Set (Site n)) (A : Form1 N r) (x : Site r) :
    Ds1 a (W.cast e) (Form1.restrictOn (· ∈ D) (Form1.castₗ e A)) (x.cast e) =
      Ds1 a W (Form1.restrictOn (· ∈ Site.cast e ⁻¹' D) A) x := by
  subst e
  rfl

/-- The local estimate of Supplement `prop:form-defect` for a field small near the cut,
provided the shell indices of run B are at most one above the smallness scale. -/
theorem exists_hasDivergenceDefect_of_margin (N h : ℕ) [NeZero N] (hh : 4 ≤ h) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ (S : SeqDom), hS S = h →
      ∀ (s : S.IsLocalShift), S.L ≤ S.R * S.L ^ S.mM →
      ∀ (G : GaugeGroup N) (j : ℕ) (U : Config N (SequenceAverages.N0 s.fine)),
        s.IsSmallNearCut G U j α → (∀ x, s.fine.toDomSeq.sc x ≤ j + 1) →
        s.HasDivergenceDefect U β C := by
  obtain ⟨c, C, hc, hC, hb⟩ := IsCollarExtension.exists_norm_Ds1_restrictOn_sub_le N h
  refine ⟨min 1 (c / 6), C, by positivity, hC, ?_⟩
  intro β hβ S hS' s hR G j U hU hsc A w x hx
  subst hS'
  set α := min 1 (c / 6)
  have hα : 0 < α := by positivity
  have hα₁ : α ≤ 1 := min_le_left ..
  have hL := L_eq S
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  obtain ⟨Q, hs, hQ⟩ := hU.small
  obtain ⟨V, Y, -, H⟩ := s.exists_isCollarExtension hU.one_le (hα₁.trans one_le_two) hs hQ
  have hk := Nat.succ_pos S.k
  have hn : 16 * hS S + 5 ≤ nn (hS S) S.mT (S.k + 1) 0 := by
    rw [nn_succ _ _ _ 0 hk]
    have := hU.four_le 1
    nlinarith
  let e := nn_succ_succ (hS S) S.mT S.k 0
  obtain ⟨y, rfl⟩ := (Site.castEquiv e).surjective x
  rw [Site.castEquiv_apply] at hx ⊢
  obtain ⟨hy, hy'⟩ := s.mem_dir_and_up_mem_fineSites hx
  let z := up (hS S) S.mT (S.k + 1) 0 y
  let n := s.fine.toDomSeq.sc w
  have hread (v) (hv : dinf v z ≤ 4 * hS S + 1) : v ∈ shellSites s.fine w :=
    mem_shellSites_of_dinf s.fine hR w.2 hy' (hv.trans (by change _ ≤ 2 * S.L; omega))
      (.inl (hv.trans_lt (by change _ < 2 * S.L; omega)))
  have hω : 6 * α / ((S.L : ℝ) ^ j) ^ 2 ≤ 6 / ((S.L : ℝ) ^ j) ^ 2 := by
    gcongr
    linarith
  have hωc : 6 * α / ((S.L : ℝ) ^ j) ^ 2 ≤ c := by
    refine (div_le_self (by positivity) (one_le_pow₀ (one_le_pow₀ hL₁))).trans ?_
    have : α ≤ c / 6 := min_le_right ..
    linarith
  have hsp : sp S.L s.fine.k n = ((2 * hS S + 1 : ℕ) : ℝ) ^ n * ‖aC s.fine‖ := by
    rw [← hL, aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos _).le]
    rfl
  have hM := localFormNorm_nonneg s.fine U β A w
  have hA := isShellMajorant_localFormNorm s.fine U β A w
  have hw := shellWeight_nonneg (β := β) (n := s.formShell w) (zero_le_one.trans hL₁)
  have hb' := hb (m := S.mT) (j := 0) hk hn H (by positivity) hωc (A := A) (y := y)
    (n := n) hy (aC_ne _) hM hw
    (by rw [← hL]; exact mul_pow_le_shellWeight hL₁ hβ.2.le (hsc w) hω)
    (fun ρ v hv ↦ (hA.value ρ v (hread v hv)).trans_eq (congrArg (· * _) hsp))
    (fun q v hv ↦ hA.gradient q v (hread v hv)) ?_
  · rw [mul_comm (aC s.fine), ← s.aC_eq_mul_aC_fine, ← Ds1_restrictOn_cast e] at hb'
    refine (congrArg norm (congrArg (fun b ↦ _ - b) ?_)).trans_le hb'
    exact Form0.castₗ_apply_cast e _ y
  rcases Nat.lt_or_ge 1 n with hn' | hn'
  · have hz : 2 ≤ s.fine.toDomSeq.sc z := by
      unfold z
      rw [sc_of_mem_blk s.fine w.2 hy']
      exact hn'
    refine .inr ⟨fun t ht ↦ s.mem_cast_dir_of_dinf_up hh hR hz (by rw [hL]; exact ht),
      fun v v' hv hv' hne hd γ hγ q ↦ ?_⟩
    exact hA.norm_sub_le hM (by change 8 ≤ S.L; omega) hβ hn' (hread v hv) (hread v' hv')
      hne (hd.trans (by change _ ≤ 2 * S.L; omega)) hγ q
  · exact .inl ⟨hn', shellWeight_of_nonpos (by change (n : ℤ) - 1 ≤ 0; omega)⟩

end Lattices.SeqDom.IsLocalShift

/-- On the local cubes of Supplement `def:two-local-sequences` the field of run B is small near the
cut, at a scale at most one below its last layer, and the separation is at least one block. -/
theorem onLocalCubes_isSmallNearCut (G : GaugeGroup N) (L : ℕ) (α δ : ℝ) :
    OnLocalCubes G L 1 0 0 α δ fun {T} b t U _ ↦ b ≤ 4 →
      T.L ≤ T.R * T.L ^ T.mM ∧
        ∃ j, t.IsSmallNearCut G U j α ∧ ∀ x, t.fine.toDomSeq.sc x ≤ j + 1 := by
  intro S hSL s e m b hme heM j hj hj₀ c U _ _ _ _ _ _ hs _ _
  subst hSL
  refine ⟨?_, j + 1, ⟨by omega, hn_of_mM s.fine (by change 2 ≤ S.mM; omega), _, hs,
    s.cubeShift_margin b hme heM hj c hj₀⟩, s.cubeShift_sc_le b hme heM hj c hj₀⟩
  change S.L ≤ S.L ^ (e - m) * S.L ^ m
  rw [← pow_add]
  exact Nat.le_self_pow (by omega) _

/-- The divergence estimate on the local cubes of Supplement `prop:form-defect`.
The constant precedes the Hölder exponent and the rate. -/
theorem exists_hasDivergenceDefect [NeZero N] (G : GaugeGroup N) (L : ℕ)
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α C : ℝ), 0 < α ∧ 0 < C ∧ ∀ β ∈ Set.Ioo (0 : ℝ) 1,
      ∀ δ : ℝ, 0 < δ → OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ fun b t U _ ↦ b ≤ 4 →
        t.HasDivergenceDefect U β C := by
  obtain ⟨α, C, hα, hC, H⟩ :=
    Lattices.SeqDom.IsLocalShift.exists_hasDivergenceDefect_of_margin N ((L - 1) / 2) (by omega)
  refine ⟨0, 0, 0, α, C, hα, hC, fun β hβ _ _ ↦ ?_⟩
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hsU hsV hb
  obtain ⟨hR, j', hU, hsc⟩ := onLocalCubes_isSmallNearCut G L α _ S hSL s e m b hme heM j hj hj₀ c U
    hm he hd hT hw hl hsU hsV hb
  exact H β hβ _ (by subst hSL; rfl) _ hR G j' U hU hsc

end CoreLean
