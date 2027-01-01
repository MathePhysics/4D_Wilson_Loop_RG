module

public import CoreLean.WilsonLoop.Core.FormDefectAveraging
public import CoreLean.WilsonLoop.Core.FormGalerkin
import CoreLean.QLieC
import CoreLean.WilsonLoop.Core.FaceLift
import CoreLean.WilsonLoop.Core.FormDefectCurlSources
import CoreLean.WilsonLoop.Core.FormDefectCurvature
import CoreLean.WilsonLoop.Core.LocalCubeScalar
import CoreLean.WilsonLoop.Core.SmallOnCharts
import CoreLean.WilsonLoop.Core.StraightLiftLocality

/-!
# Mapping properties of the cut average and of the lift of one-forms

The cut average `χ_A Q₁` maps the one-forms of run B's Dirichlet domain with values in `𝔤ᶜ` to
those of run A, and the lift `𝓛` maps them back (Supplement `lem:form-lift`(ii)).

## Main statements

* `SequenceOperators.piF1_eq_self_iff`: the forms fixed by the compression.
* `MultiscaleAverages.exists_pos_straightLift_mem_lieC`: the lift preserves the values in `𝔤ᶜ` at
  a field which is small near the retained bonds.
* `Lattices.SeqDom.IsLocalShift.firstFormLift_mem_supportedOn`: the support of the lift.
* `Lattices.SeqDom.IsLocalShift.cubeShift_boxR_subset_tcube`: the boxes of the averages over
  run A's Dirichlet domain lie in the region of smallness.
* `WilsonLoop.exists_formLift_mapsTo`: both mapping properties on the local cubes.

## Implementation notes

The field is controlled only on a cube. Hence the group condition and the plaquette bound are
required on the boxes of the bonds which the operators read. The group need not be closed, because
its adjoint action preserves `𝔤ᶜ`.

## References

Supplement `lem:form-lift`(i), (ii), `def:two-local-sequences`, `prop:form-galerkin`. Core
`prop:relative-average`(i), (vi), `def:walk-cubes`(iv).
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages WalkLocal RetainedUnit
  RelativeAverage RegularAverages BlockHolonomies LatticePaths

variable {N : ℕ}

/-- The compression fixes the forms which vanish off the bonds of `D` and have their values in
`𝔤ᶜ`, the space `𝔉` of Supplement `lem:form-lift`. -/
theorem SequenceOperators.piF1_eq_self_iff {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]
    {D : Set (Site n)} {A : Form1 N n} :
    piF1 hG D A = A ↔ A ∈ Form1.supportedOn (· ∈ D) ∧ ∀ μ x, A μ x ∈ G.lieC := by
  rw [Form1.mem_supportedOn_iff_forall]
  constructor
  · intro h
    refine ⟨fun μ x hx ↦ ?_, fun μ x ↦ h ▸ QLieC.piF1_mem hG D A μ x⟩
    rw [← h]
    simp [piF1, show x ∉ bondsOf D μ from hx]
  · rintro ⟨hD, hA⟩
    funext μ x
    by_cases hx : x ∈ bondsOf D μ
    · simp [piF1, hx, piProj_self hG (hA μ x)]
    · simp [piF1, hx, hD μ x hx]

/-! ### The values of the lift -/

namespace MultiscaleAverages

/-- The diagonal blocks `N_c` preserve `𝔤ᶜ` (Supplement `lem:form-lift`(i)). The threshold depends
on `N` and `h` only, and nothing is assumed on `V` off the box of the bond. -/
theorem exists_pos_faceN_mem_lieC (N h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {G : GaugeGroup N}, G.LieInput → ∀ {m k j : ℕ} (hj : j < k),
      4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)} {κ : Fin 4} {y : Site (nn h m k (j + 1))},
      (∀ ν z, BoxBond (up h m k j y) h κ ν z → V ν z ∈ G.carrier) →
      PlaqBoundHS V (boxR (up h m k j y) (loD h) (hiD h κ κ)) c →
      ∀ W ∈ G.lieC, faceN V κ y hj W ∈ G.lieC := by
  obtain ⟨c, hc, H⟩ := exists_pos_Qstep_apply_mem_lieC N h
  refine ⟨c, hc, fun {G} hG {m k j} hj hn {V κ y} hV hP W hW ↦ ?_⟩
  -- off the box the field may be replaced by `1`
  obtain ⟨U, he, hU, hP'⟩ := exists_config_eq_on_boxBond (by omega) (p := (· ∈ G.carrier))
    G.carrier.one_mem hV hP
  rw [faceN_congr V κ y hj hn he]
  exact H hG hn (fun ρ z _ _ ↦ ⟨hU ρ z, Form1.cutOff_apply_mem (S := G.lieC)
    (G.lieCSubmodule hG).zero_mem
    (fun ν w _ ↦ straightStepT_mem_lieC U hj hG hU (fun _ _ ↦ hW) ν w) ρ z⟩) hP'

/-- **The corrected lift preserves the values in `𝔤ᶜ`, locally** (Supplement
`lem:form-lift`(ii)). The links are in `G` on the boxes of the retained bonds and of the bonds
which carry `X`, and the plaquettes are small on the boxes of the retained bonds. In contrast to
`exists_straightLift_mem_lieC` the group need not be closed, and the threshold depends on `N` and
`h` only. -/
theorem exists_pos_straightLift_mem_lieC (N h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {G : GaugeGroup N}, G.LieInput → ∀ {m k j : ℕ} (hj : j < k),
      4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)} {D : Site (nn h m k (j + 1)) → Prop}
        {X : Form1 N (nn h m k (j + 1))},
      (∀ κ w, (κ, w) ∈ Form1.bondsIn D ∨ X κ w ≠ 0 →
        ∀ ν z, BoxBond (up h m k j w) h κ ν z → V ν z ∈ G.carrier) →
      (∀ κ w, (κ, w) ∈ Form1.bondsIn D →
        PlaqBoundHS V (boxR (up h m k j w) (loD h) (hiD h κ κ)) c) →
      (∀ κ w, X κ w ∈ G.lieC) → ∀ ν z, straightLift V hj D X ν z ∈ G.lieC := by
  obtain ⟨c₁, hc₁, hQ⟩ := exists_pos_Qstep_apply_mem_lieC N h
  obtain ⟨c₂, hc₂, hF⟩ := exists_pos_faceN_mem_lieC N h
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun {G} hG {m k j} hj hn {V D X} hV hP hX ↦ ?_⟩
  refine straightLift_mem_of_local V hj (S := G.lieCSubmodule hG)
    (fun _ hg _ hW ↦ Ad_mem_lieC_of_mem G hg hW) D (fun κ w hw _ B hB ↦ ?_)
    (fun κ w hw _ _ hW ↦ faceInv_mem V κ w (G.lieCSubmodule hG)
      (hF hG hj hn (hV κ w (.inl hw)) ((hP κ w hw).mono subset_rfl (min_le_right _ _))) hW)
    hX (fun κ w hw ↦ hV κ w (hw.imp_left And.left))
  obtain ⟨U, he, hU, hP'⟩ := exists_config_eq_on_boxBond (by omega) (p := (· ∈ G.carrier))
    G.carrier.one_mem (hV κ w (.inl hw)) ((hP κ w hw).mono subset_rfl (min_le_left _ _))
  rw [Qlin_congr (by omega) he fun _ _ _ ↦ rfl]
  exact hQ hG hn (fun ρ z _ _ ↦ ⟨hU ρ z, hB ρ z⟩) hP'

end MultiscaleAverages

/-! ### The two runs -/

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift)

local notation "e₀" => nn_succ_succ (hS S) S.mT S.k 0

/-- The lift in the coordinates of run B (Supplement `lem:form-lift`(ii)). -/
theorem firstFormLift_castₗ (U : Config N (nn (hS S) S.mT (S.k + 1) 0))
    (Z : Form1 N (nn (hS S) S.mT (S.k + 1) 1)) :
    s.firstFormLift U (Form1.castₗ e₀ Z) =
      straightLift U (Nat.succ_pos S.k) (fun z ↦ Site.cast e₀ z ∈ s.dir) Z :=
  congrArg (straightLift U (Nat.succ_pos S.k) _) ((Form1.castₗ e₀).symm_apply_apply Z)

/-- The lift of a form on the bonds of run A's Dirichlet domain is supported on the blocks over
this domain (Supplement `lem:form-lift`(ii)). -/
theorem firstFormLift_mem_supportedOn (U : Config N (nn (hS S) S.mT (S.k + 1) 0))
    {D : Set (Site (SequenceAverages.N0 s.fine))}
    (hD : ∀ y : Site (nn (hS S) S.mT (S.k + 1) 1), y.cast e₀ ∈ s.dir →
      RegB (up (hS S) S.mT (S.k + 1) 0 y) (hS S) ⊆ D)
    {X : Form1 N (SequenceAverages.N0 S)} (hX : X ∈ Form1.supportedOn (· ∈ s.dir)) :
    s.firstFormLift U X ∈ Form1.supportedOn (· ∈ D) := by
  obtain ⟨Z, rfl⟩ := (Form1.castₗ e₀).surjective X
  have hZ : Z ∈ Form1.supportedOn (fun z ↦ Site.cast e₀ z ∈ s.dir) := by
    refine Form1.mem_supportedOn_iff_forall.2 fun μ z hz ↦ ?_
    have h := Form1.mem_supportedOn_iff_forall.1 hX μ (z.cast e₀) fun hb ↦
      hz ⟨hb.1, (congrArg (· ∈ s.dir) (Site.cast_add_unit e₀ z μ)).mpr hb.2⟩
    exact (Form1.cast_apply_cast e₀ Z μ z).symm.trans h
  have hT := Form1.mem_supportedOn_iff_forall.1
    (straightLift_mem_supportedOn U (Nat.succ_pos S.k) _ hZ)
  rw [firstFormLift_castₗ]
  have hblock (z : Site (nn (hS S) S.mT (S.k + 1) 0))
      (hz : Site.cast e₀ (blockIndex (Nat.succ_pos S.k) z) ∈ s.dir) : z ∈ D := by
    obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex (Nat.succ_pos S.k) z
    exact hD _ hz ⟨_, BlockPaths.offP_inM _ x, hx⟩
  exact Form1.mem_supportedOn_iff_forall.2 fun μ z hz ↦
    hT μ z fun hb ↦ hz ⟨hblock z hb.1, hblock _ hb.2⟩

variable (N) in
/-- **The lift preserves the values in `𝔤ᶜ`** (Supplement `lem:form-lift`(ii)), for the forms on
the bonds of run A's Dirichlet domain. It suffices that on the boxes of these bonds `U` has its
values in `G` and plaquettes within `c` of `1` in the Hilbert–Schmidt norm. This is the counterpart
of `exists_pos_restrictQ_mem_lieC`. -/
theorem exists_pos_firstFormLift_mem_lieC (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {G : GaugeGroup N}, G.LieInput →
      ∀ {S : SeqDom} (s : S.IsLocalShift), S.L = L →
      4 * hS S + 4 ≤ SequenceAverages.N0 s.fine →
      ∀ {U : Config N (SequenceAverages.N0 s.fine)} {X : Form1 N (SequenceAverages.N0 S)},
      (∀ κ (y : Site (nn (hS S) S.mT (S.k + 1) 1)),
        y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
        (y + unit _ κ).cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
        PlaqBoundHS U (boxR (up (hS S) S.mT (S.k + 1) 0 y) (loD (hS S)) (hiD (hS S) κ κ)) c ∧
          ∀ ρ z, z ∈ boxR (up (hS S) S.mT (S.k + 1) 0 y) (loD (hS S)) (hiD (hS S) κ κ) →
            z + unit _ ρ ∈ boxR (up (hS S) S.mT (S.k + 1) 0 y) (loD (hS S)) (hiD (hS S) κ κ) →
              U ρ z ∈ G.carrier) →
      X ∈ Form1.supportedOn (· ∈ s.dir) → (∀ μ x, X μ x ∈ G.lieC) →
      ∀ μ x, s.firstFormLift U X μ x ∈ G.lieC := by
  obtain ⟨c, hc, H⟩ := exists_pos_straightLift_mem_lieC N ((L - 1) / 2)
  refine ⟨c, hc, ?_⟩
  rintro G hG S s rfl hn U X hU hXs hX
  rw [show (S.L - 1) / 2 = hS S from rfl] at H
  obtain ⟨Z, rfl⟩ := (Form1.castₗ (nn_succ_succ (hS S) S.mT S.k 0)).surjective X
  have hZ (κ) (w : Site (nn (hS S) S.mT (S.k + 1) 1)) :=
    Form1.cast_apply_cast (nn_succ_succ (hS S) S.mT S.k 0) Z κ w
  refine fun μ x ↦ Set.mem_of_eq_of_mem (congrFun₂ (s.firstFormLift_castₗ U Z) μ x) ?_
  refine H hG (m := S.mT) (k := S.k + 1) (j := 0) (Nat.succ_pos S.k) hn (V := U)
    (D := fun z ↦ Site.cast (nn_succ_succ (hS S) S.mT S.k 0) z ∈ s.dir) (X := Z)
    (fun κ w hw ν z hz ↦ ?_) (fun κ w hw ↦ (hU κ w hw.1 hw.2).1) (fun κ w ↦ hZ κ w ▸ hX κ _) μ x
  have hb : Site.cast (nn_succ_succ (hS S) S.mT S.k 0) w ∈ s.dir ∧
      Site.cast (nn_succ_succ (hS S) S.mT S.k 0) (w + unit _ κ) ∈ s.dir := by
    rcases hw with hw | hw
    · exact hw
    · rw [Site.cast_add_unit]
      by_contra hb
      exact hw ((hZ κ w).symm.trans (Form1.mem_supportedOn_iff_forall.1 hXs κ _ hb))
  have hbox := mem_boxR_of_boxBond hz
  exact (hU κ w hb.1 hb.2).2 ν z hbox.1 hbox.2

/-- The boxes of the averages over run A's Dirichlet domain lie in the region of smallness of run B
(Supplement `def:two-local-sequences`(iii)). For the blocks alone this is
`cubeShift_regB_subset_tcube`. -/
theorem cubeShift_boxR_subset_tcube (b : ℕ) {e m : ℕ} (hme : m + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {j : ℕ} (hj : j ≤ S.k) (c : Tor (ellT S.L S.mT)) (hj₀ : 0 < j)
    {y : Site (nn (hS S) S.mT (S.k + 1) 1)}
    (hy : y.cast e₀ ∈ (s.cubeShift b hme heM hj c hj₀).dir) (κ : Fin 4) :
    boxR (up (hS S) S.mT (S.k + 1) 0 y) (loD (hS S)) (hiD (hS S) κ κ) ⊆
      tcube s.fine (j + 1) c (b + 9) := by
  intro z hz
  have hd := s.dist_levelPoint_le_of_dinf_up (r := 2) (w := y) (x := z)
    ((dinf_le_of_mem_plaqBox_up hz).trans (by rw [L_eq S]; omega))
  refine s.cubeShift_margin b hme heM hj c hj₀ _
    (((s.cubeShift b hme heM hj c hj₀).mem_cast_dir_iff y).1 hy) z (hd.trans ?_)
  have h₁ := Lattices.sp_pos (k := S.k + 1) S.Lpos 1
  have h₂ : sp S.L (S.k + 1) 1 ≤ sp S.L (S.k + 1) (j + 2) := s.fine.sp_mono (by omega)
  change _ ≤ 10 * sp S.L (S.k + 1) (j + 2)
  change (((2 : ℕ) : ℝ) + 1 / 2) * sp S.L (S.k + 1) 1 ≤ _
  push_cast
  linarith

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

open Lattices.SeqDom.IsLocalShift

variable [NeZero N] {G : GaugeGroup N}

/-- **Mapping properties of the cut average and of the lift** (Supplement `lem:form-lift`(ii)) on
the local cubes: `χ_A Q₁` maps `𝔉^B` into `𝔉^A`, and `𝓛` maps `𝔉^A` into `𝔉^B`. These are the fields
`average` and `lift` of `HasFormGalerkinEstimates`. The threshold `α` precedes the size thresholds
and the rate. The size conditions of `OnLocalCubes` and its smallness of the averaged field are not
used. -/
theorem exists_formLift_mapsTo (hG : G.LieInput) (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ (m₀ e₀ d₀ : ℕ) (δ : ℝ), OnLocalCubes G L m₀ e₀ d₀ α δ fun _ t U D ↦
      (∀ A, piF1 hG D A = A → piF1 hG t.dir (t.restrictQ U A) = t.restrictQ U A) ∧
      (∀ X, piF1 hG D (t.firstFormLift U (piF1 hG t.dir X)) =
        t.firstFormLift U (piF1 hG t.dir X)) := by
  obtain ⟨c₁, hc₁, hQ⟩ := exists_pos_restrictQ_mem_lieC N L
  obtain ⟨c₂, hc₂, hT⟩ := exists_pos_firstFormLift_mem_lieC N L
  refine ⟨min 2 (min c₁ c₂ / 6), by positivity, ?_⟩
  intro _ _ _ _ S hSL s e m b hme heM j hj hj₀ c U _ _ _ _ _ _ hs _
  let t := s.cubeShift b hme heM hj c hj₀
  have hn : 4 * hS S + 4 ≤ SequenceAverages.N0 t.fine :=
    SFBounds.hn_of_mM s.fine (by change 2 ≤ S.mM; omega) 0
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hα : 6 * min 2 (min c₁ c₂ / 6) / ((S.L : ℝ) ^ (j + 1)) ^ 2 ≤ min c₁ c₂ :=
    (div_le_self (by positivity) (one_le_pow₀ (one_le_pow₀ hL))).trans
      (by linarith [min_le_right (2 : ℝ) (min c₁ c₂ / 6)])
  have hP := hs.plaqBoundHS_of_le (min_le_left _ _)
  rw [show (2 : ℝ) + 2 * 2 = 6 by norm_num] at hP
  have hbox {y} (hy) (κ) := s.cubeShift_boxR_subset_tcube b hme heM hj c hj₀ (y := y) hy κ
  refine ⟨fun A hA ↦ ?_, fun X ↦ ?_⟩
  · have hA := ((piF1_eq_self_iff hG).1 hA).2
    exact (piF1_eq_self_iff hG).2 ⟨t.restrictQ_supportedOn U A, hQ hG t hSL hn fun κ y hy _ ↦
      ⟨hP.mono (hbox hy κ) (hα.trans (min_le_left _ _)), fun ρ z hz hz' ↦
        ⟨hs.apply_mem_carrier (hbox hy κ hz) (hbox hy κ hz'), hA ρ z⟩⟩⟩
  · obtain ⟨hX, hX'⟩ := (piF1_eq_self_iff hG).1 (piF1_idem hG t.dir X)
    exact (piF1_eq_self_iff hG).2 ⟨t.firstFormLift_mem_supportedOn U
      (fun y hy ↦ s.cubeShift_regB_subset b hme heM hj c hj₀ hy) hX,
      hT hG t hSL hn (fun κ y hy _ ↦ ⟨hP.mono (hbox hy κ) (hα.trans (min_le_right _ _)),
        fun ρ z hz hz' ↦ hs.apply_mem_carrier (hbox hy κ hz) (hbox hy κ hz')⟩) hX hX'⟩

end WilsonLoop

end CoreLean
