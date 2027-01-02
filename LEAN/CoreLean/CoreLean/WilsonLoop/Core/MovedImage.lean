module

public import CoreLean.WilsonLoop.Core.MovedImageCurvature
public import CoreLean.WilsonLoop.Core.TensorDivergenceDomain
import CoreLean.LAStepTop
import CoreLean.WilsonLoop.Core.CoarseCorrectionGauge
import CoreLean.WilsonLoop.Core.CurrentRemainderOn
import CoreLean.WilsonLoop.Core.CurvatureAtPlaquette
import CoreLean.WilsonLoop.Core.DivergenceFormsAffine
import CoreLean.WilsonLoop.Core.DivergenceFormsCongr
import CoreLean.WilsonLoop.Core.DivergenceFormsOfGrid
import CoreLean.WilsonLoop.Core.DomainCellUnion
import CoreLean.WilsonLoop.Core.LiftCorrectionGauge
import CoreLean.WilsonLoop.Core.RegularAverageSecondValues
import CoreLean.WilsonLoop.Core.SourceMapLocality
import CoreLean.WilsonLoop.Core.TensorPatchGauge
import CoreLean.WilsonLoop.Core.TransportPatchCover
import CoreLean.WilsonLoop.Core.TransportPatchFields

/-!
# The image of a moved pair

Supplement `lem:moved-image`. Compare the pull-back of a real field and its current with
the current of the pulled field. The two errors are the divergence of the curvature
difference and the difference of the transport corrections. Subtraction gives the
comparison for `eq:moved-forms`.

## Main definitions

* `IsRealDivergenceFormsOn`: forms `(K, ψ, p)` with values in `𝔤` and the five numbers at most `γ`.

## Main statements

* `exists_transportDefect_frames` assembles the local tensor frames for `p^δ` from a fine-grid
  cover (`exists_cover_tensorPatch`), the extension of the gauged fields
  (`exists_near_patch_fields`) and the gauge identities for the lifted and the coarse correction.
* `exists_pullForms_second_sub_current`: the comparison for one field.
* `exists_pullForms_second_movedPair_sub`: the comparison for the two endpoints of a move.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop Blocks BlockPaths LatticeKappa
  PairTerms RegularAverages RelativeAverage RetainedUnit Transports AxialReference BlockHolonomies

namespace Lattices.SeqDom.IsLocalShift

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {A : SeqDom}

local notation "Fine" => SequenceAverages.N0
local notation "toA" => nn_succ_succ (hS A) A.mT A.k 0

/-- The size in Supplement `lem:moved-image`, retaining the quadratic dependence on the
combined smallness parameter and allowing every exponent between zero and one. -/
def imageSize (A : SeqDom) (j : ℕ) (β C r : ℝ) : ℝ :=
  C / (β * (1 - β)) * r ^ 2 * (a0 A / sp A.L A.k j) ^ (1 - β)

variable {s : A.IsLocalShift} {j : ℕ} {X : Set (Tor (ellT A.L A.mT))}
  {αr ρ : ℝ} {U : Config N (Fine s.fine)}

attribute [local instance] ChangeOfBase.neZero_hS ChangeOfBase.neZero_mT

local notation "grid[" S "]" => ChangeOfBase.grid (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- The forms `𝔰 = (K, ψ, p)` of run A in Supplement `lem:moved-image`, with one number `γ`:
`K` and `ψ` have their values in `𝔤` at the sites within one step of `X`, `p` has its values in
`𝔤` and `a_j³ ‖p‖ ≤ γ` at all bonds with the first end in `X`, and the five numbers of
`f_𝔰 = D^*K + Dψ + p` on `X` are at most `γ` (`DivergenceFormsOn`, whose numbers of `p` are read
at the interior bonds only). The `0`-form of `E` is not restricted. -/
structure IsRealDivergenceFormsOn (hG : G.LieInput) (β : ℝ) (X : Set (Tor (ellT A.L A.mT)))
    (V : Config N (Fine A)) (j : ℕ) (γ : ℝ) (E : BaseForms N A) : Prop where
  K_mem : ∀ μ ν x, (∃ x' ∈ fineSet A X, dinf x x' ≤ 1) → E.K μ ν x ∈ G.lie
  ψ_mem : ∀ x, (∃ x' ∈ fineSet A X, dinf x x' ≤ 1) → E.ψ x ∈ G.lie
  p_mem : ∀ μ, ∀ x ∈ fineSet A X, E.p μ x ∈ G.lie
  p_le : ∀ μ, ∀ x ∈ fineSet A X, sp A.L A.k j ^ 3 * ‖E.p μ x‖ ≤ γ
  forms : DivergenceFormsOn A hG β X V j γ (E.second V) E.K E.ψ E.p

/-- The forms of a difference, as `𝔰_δ` in Supplement `lem:moved-image` at two points. -/
theorem IsRealDivergenceFormsOn.comb_neg_one {hG : G.LieInput} {β γ δ : ℝ}
    {X : Set (Tor (ellT A.L A.mT))} {V : Config N (Fine A)} {j : ℕ} {D E : BaseForms N A}
    (hD : IsRealDivergenceFormsOn hG β X V j γ D) (hE : IsRealDivergenceFormsOn hG β X V j δ E) :
    IsRealDivergenceFormsOn hG β X V j (γ + δ) (D.comb (-1) E) where
  K_mem μ ν x hx := by
    simp only [BaseForms.comb, neg_one_smul, ← sub_eq_add_neg]
    exact (G.lieSubmodule hG).sub_mem (hD.K_mem μ ν x hx) (hE.K_mem μ ν x hx)
  ψ_mem x hx := by
    simp only [BaseForms.comb, neg_one_smul, ← sub_eq_add_neg]
    exact (G.lieSubmodule hG).sub_mem (hD.ψ_mem x hx) (hE.ψ_mem x hx)
  p_mem μ x hx := by
    simp only [BaseForms.comb, neg_one_smul, ← sub_eq_add_neg]
    exact (G.lieSubmodule hG).sub_mem (hD.p_mem μ x hx) (hE.p_mem μ x hx)
  p_le μ x hx := by
    simp only [BaseForms.comb, neg_one_smul, ← sub_eq_add_neg]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
      (pow_nonneg (Lattices.sp_pos A.Lpos j).le 3)).trans ?_
    rw [mul_add]
    exact add_le_add (hD.p_le μ x hx) (hE.p_le μ x hx)
  forms := by simpa only [norm_neg, norm_one, one_mul] using hD.forms.comb (-1) hE.forms

omit [NeZero N] in
/-- Apply Supplement `lem:tensor-divergence`(iii) with real Lie algebra values to all
the cells of a domain, keeping the values of the forms at the boundary. -/
private theorem exists_image_forms (hG : G.LieInput)
    (hL : 28 ≤ A.L) (hj₀ : 1 ≤ j) (hj : j ≤ A.k)
    (hd : (grid[A].cells j hj).IsUnion (finFine A X))
    {V : Config N (Fine A)} {g : Form1 N (Fine A)}
    (hV : ∀ b ∈ bondsIn (siteNbhd (finFine A X) 1), V b.1 b.2 ∈ G.carrier)
    {B β : ℝ} (hB : 0 ≤ B) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ q ∈ (grid[A].cells j hj).inner (finFine A X),
      HasTensorFrame (S := grid[A]) G G.lie j V g
        ((grid[A].cells j hj).tensorPatch (finFine A X) q) 1 B (a0 A / sp A.L A.k j)) :
    ∃ E : BaseForms N A,
      (∀ μ, ∀ x ∈ fineSet A X, g μ x = E.second V μ x) ∧
      IsRealDivergenceFormsOn hG β X V j
        (tensorDivergenceSize grid[A] j β 1 B (a0 A / sp A.L A.k j)) E := by
  have ht := Lattices.sp_pos (k := A.k) A.Lpos j
  have h₀ := a0_pos A
  have hs : 6 ≤ (grid[A].cells j hj).side := by
    change 6 ≤ (2 * hS A + 1) ^ j
    rw [← L_eq A]
    exact (show 6 ≤ A.L by omega).trans (Nat.le_self_pow (by omega) _)
  obtain ⟨F, hF, hsize, hp, -⟩ := TensorDivergence.exists_forms_of_tensorFrames G
    (G.lieSubmodule hG) (fun _ hW _ ↦ GaugeGroup.Ad_mem_lie hW) grid[A] j hj (finFine A X)
    hd hs V g hV hβ.1 hβ.2 zero_le_one hB
    (by positivity : 0 ≤ a0 A / sp A.L A.k j) _ Finset.Subset.rfl hf
  have hγ : 0 ≤ tensorDivergenceSize grid[A] j β 1 B (a0 A / sp A.L A.k j) := by
    have := LocalLaplacian.CS_pos hβ.1 hβ.2
    rw [tensorDivergenceSize, ChangeOfBase.grid_spacing_seq, ChangeOfBase.grid_spacing_seq,
      A.sp_zero]
    positivity
  have hD := (hF.isFormOf (G := G) fun _ ↦ GaugeGroup.lie_subset_lieC).divergenceFormsOn_of_subset
    hsize hγ hG (X := X) (fun _ hx ↦ mem_finFine.2 hx)
  rw [ChangeOfBase.grid_spacing_seq] at hp
  refine ⟨{ A := 0, K := F.K, ψ := F.ψ, p := F.p }, fun μ x hx ↦ ?_,
    { K_mem := fun μ ν x ⟨x', hx', hd⟩ ↦
        hF.K_mem x (mem_siteNbhd.2 ⟨x', mem_finFine.2 hx', hd⟩) μ ν
      ψ_mem := fun x ⟨x', hx', hd⟩ ↦ hF.ψ_mem x (mem_siteNbhd.2 ⟨x', mem_finFine.2 hx', hd⟩)
      p_mem := fun μ x hx ↦ hF.p_mem x (mem_finFine.2 hx) μ
      p_le := fun μ x hx ↦ hp x (mem_finFine.2 hx) μ
      forms := hD }⟩
  have hx' := mem_finFine.2 hx
  have he := hF.eq x hx' μ
  rwa [CubeGrid.sum_tensorPartition hd hs (subset_siteNbhd _ 1 hx'), one_smul,
    ChangeOfBase.grid_spacing_zero_seq] at he

/-- The correction `p^δ` in Supplement `lem:moved-image`, before applying
`lem:tensor-divergence`(iii). -/
def transportDefect (s : A.IsLocalShift) (hG : G.LieInput) (U : Config N (Fine s.fine))
    (Z : Form1 N (Fine s.fine)) : Form1 N (Fine A) :=
  s.torusLiftT U (transportCorrection (aC s.fine) hG U Z) -
    transportCorrection (aC A) hG (s.twoRunAverage U) (s.realPull hG U Z).A

/-- The decomposition into `D* K^δ + p^δ` in the proof of Supplement `lem:moved-image`. -/
theorem second_realPull (s : A.IsLocalShift) (hG : G.LieInput) (U : Config N (Fine s.fine))
    (Z : Form1 N (Fine s.fine)) :
    (s.realPull hG U Z).second (s.twoRunAverage U) =
      current (aC A) hG ((s.realPull hG U Z).cfg (s.twoRunAverage U)) +
        Ds2 (aC A) (s.twoRunAverage U) ((s.realPull hG U Z).K -
          curv (aC A) hG ((s.realPull hG U Z).cfg (s.twoRunAverage U))) +
        s.transportDefect hG U Z := by
  have hψ : (s.realPull hG U Z).ψ = 0 := map_zero (firstQp U)
  unfold BaseForms.second
  rw [hψ, D0_zero, Ds2_sub]
  funext μ x
  simp only [transportDefect, current, transportCorrection, BaseForms.cfg, realPull, pullForms_A,
    pullForms_p, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, add_zero, realForms]
  abel

namespace TransportPatch

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {Z : Form1 N (Fine s.fine)} {Y : Finset (Site (Fine A))}

omit [NeZero N] in
/-- The gauge of Supplement `lem:moved-image` on the `5L + 3` neighbourhood of the block
centres. The fine-grid cover is `exists_cover_tensorPatch`. -/
private theorem exists_gauge_transportPatch (hL : 28 ≤ A.L)
    (h : IsRegularAverageSetting G s j X U αr)
    {q : (grid[A].cells j h.le_k).Idx} (hq : q ∈ (grid[A].cells j h.le_k).inner (finFine A X)) :
    ∃ u : Site (Fine s.fine) → G.carrier,
      ∀ b ∈ bondsIn (siteNbhd
        (s.blockCentres ((grid[A].cells j h.le_k).tensorPatch (finFine A X) q)) (5 * A.L + 3)),
        hs ((U.gauge (fun x ↦ u x) b.1 b.2 : Mat) - 1) ≤
          9 * (A.L : ℝ) ^ (j + 1) * (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2) := by
  obtain ⟨d, Q, q', hd, hn, hQ, hq', hr, hsub, hfit⟩ :=
    exists_cover_tensorPatch s hL h.one_le h.le_k hq
  have hX := (Finset.coe_subset.mpr hfit).trans (plusCollar_subset (s := s) (X := X))
  have ha := h.nonneg
  obtain ⟨u, hu⟩ := d.exists_gauge_siteNbhd_unionSites G hn hQ hq' (by omega) hr
    (U := U) (fun b hb ↦ h.mem_carrier _ _ ⟨hX (mem_bondsIn.1 hb).1, hX (mem_bondsIn.1 hb).2⟩)
    (h.plaqBoundHS.mono hX le_rfl) (by positivity)
  refine ⟨u, fun b hb ↦ ?_⟩
  simpa only [hd, Nat.cast_pow] using hu b (bondsIn_mono (siteNbhd_mono hsub le_rfl) hb)

/-- The local products in Supplement `lem:moved-image` for a field already near the trivial
one. Transport the tensor and the residual to run A, keeping the global tensor bound and
the identity `eq:tensor-form` on `Y` with the flat differences of Core `def:differences`. -/
private theorem exists_transportDefect_tensor_of_near (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 28 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L →
      ∀ {j : ℕ} {Y : Finset (Site (Fine A))} {V : Config N (Fine s.fine)}
        {ξ : Form1 N (Fine s.fine)} {r : ℝ}, 0 ≤ r → r ≤ c →
      IsGField G V → (∀ μ z, ξ μ z ∈ G.lie) →
      IsNearTrivialOn V ξ (a0 s.fine) (sp A.L A.k j) r
        (siteNbhd (s.blockCentres Y) (5 * A.L + 1)) →
      ∃ (T : Form2 N (Fine A)) (p : Form1 N (Fine A)),
        (∀ σ μ x, T σ μ x ∈ G.lie ∧ sp A.L A.k j ^ 3 * ‖T σ μ x‖ ≤ C * r ^ 2 * a0 A) ∧
        ∀ x ∈ Y, ∀ μ, p μ x ∈ G.lie ∧
          sp A.L A.k j ^ 3 * ‖p μ x‖ ≤ C * r ^ 2 * (a0 A / sp A.L A.k j) ∧
          s.transportDefect hG V ξ μ x = Ds1 (aC A) 1 (fun σ ↦ T σ μ) x + p μ x := by
  obtain ⟨c, C, hc, hC, H⟩ :=
    exists_tensor_sub_transportCorrection_five hG hGc ((L - 1) / 2) (by omega)
  refine ⟨c, C, hc, hC, ?_⟩
  rintro A s rfl j Y V ξ r hr hrc hV hξ hnear
  rw [← show hS A = (A.L - 1) / 2 from rfl] at H
  let e := nn_succ_succ (hS A) A.mT A.k 0
  let S := {y : Site (nn (hS A) A.mT (A.k + 1) 1) | y.cast e ∈ Y}
  have hm : ((2 * hS A + 1 : ℕ) : ℝ) * a0 s.fine = a0 A := by
    rw [← L_eq A, L_mul_a0_fine]
  have hin (y) (hy : y ∈ S) (z : Site (Fine s.fine))
      (hz : dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 5 * (2 * hS A + 1) + 1) :
      z ∈ siteNbhd (s.blockCentres Y) (5 * A.L + 1) := by
    refine mem_siteNbhd.2 ⟨_, mem_blockCentres.2 ⟨y.cast e, hy, rfl⟩, ?_⟩
    rwa [s.fineBase_cast, L_eq A]
  obtain ⟨T, p, hT, hp⟩ := H (m := A.mT) (k := A.k) (A.one_le_mT.trans (Nat.le_add_right _ _))
    V hV ξ hξ (a0_pos s.fine) (hm.trans_le (a0_le_sp j)) hr hrc S
    (fun y hy μ z hz ↦ hnear.link_le μ z (hin y hy z hz))
    (fun y hy μ ν z hz ↦ hnear.plaq_le μ ν z (hin y hy z hz))
    (fun y hy μ ν z hz ↦ hnear.field_le μ ν z (hin y hy z hz))
  rw [hm] at hp hT
  refine ⟨Form2.cast e T, Form1.cast e p, ?_, ?_⟩
  · intro σ μ x
    obtain ⟨y, rfl⟩ := Site.cast_surjective e x
    rw [Form2.cast_apply_cast]
    exact hT σ μ y
  intro x hx μ
  obtain ⟨y, rfl⟩ := Site.cast_surjective e x
  rw [Form1.cast_apply_cast]
  refine ⟨(hp y hx μ).1, (hp y hx μ).2.1, ?_⟩
  have hcast {m n : ℕ} (e : m = n) (a : ℂ) (F : Form2 N m) (w : Site m) :
      Ds1 a 1 (fun σ ↦ Form2.cast e F σ μ) (w.cast e) = Ds1 a 1 (fun σ ↦ F σ μ) w := by
    subst e
    rfl
  rw [hcast, transportDefect, Pi.sub_apply, Pi.sub_apply, torusLiftT_apply_cast]
  exact (hp y hx μ).2.2

end TransportPatch

/-- The patch gauges and local products for `p^δ` in Supplement `lem:moved-image`: for every
cell `q` of side `a_j` in `X`, on the cells of `X` which touch `q`, `p^δ` is in one gauge the sum of
the flat divergence of a tensor and of a form, both quadratic in `αr + ρ`. The grid and the
one-site layer are those of `lem:tensor-divergence`(iii); `X` is a union of the cells by
`isUnion_cells_finFine`. -/
theorem exists_transportDefect_frames (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 28 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L →
      ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (Fine s.fine)}
        {αr ρ : ℝ} (h : IsRegularAverageSetting G s j X U αr), αr + ρ ≤ c →
      ∀ Z : Form1 N (Fine s.fine),
      RealFieldNumbersOn G s.fine (plusDomain A X) (j + 1) U ρ Z →
      ∀ q ∈ (grid[A].cells j h.le_k).inner (finFine A X),
        HasTensorFrame (S := grid[A]) G G.lie j (s.twoRunAverage U) (s.transportDefect hG U Z)
          ((grid[A].cells j h.le_k).tensorPatch (finFine A X) q)
          1 (C * (αr + ρ) ^ 2) (a0 A / sp A.L A.k j) := by
  obtain ⟨c, C, hc, hC, H⟩ := TransportPatch.exists_transportDefect_tensor_of_near hG hGc L hL
  obtain ⟨d, hd, Hd⟩ := exists_lift_correction_gauge hG L hL
  obtain ⟨e, he, He⟩ := exists_coarse_correction_gauge hG hGc L hL
  let B := 9 * Real.sqrt N + 2
  have hB : 0 < B := by unfold B; positivity
  refine ⟨min c (min d e) / B, C * B ^ 2, by positivity, by positivity, ?_⟩
  rintro A s rfl j X U αr ρ h hr Z hZ q hq
  let Y := (grid[A].cells j h.le_k).tensorPatch (finFine A X) q
  obtain ⟨u, hu⟩ := TransportPatch.exists_gauge_transportPatch hL h hq
  obtain ⟨V, ξ, hV, hξ, hU, hX, hnear⟩ :=
    exists_near_patch_fields hL h hZ (Y := Y)
      TensorDivergence.tensorPatch_subset u hu
  have hr₀ := mul_nonneg hB.le (add_nonneg h.nonneg hZ.nonneg)
  have hr' : B * (αr + ρ) ≤ min c (min d e) := (le_div_iff₀' hB).mp hr
  obtain ⟨h₁, hde⟩ := le_min_iff.mp hr'
  obtain ⟨h₂, h₃⟩ := le_min_iff.mp hde
  obtain ⟨T, p, hT, hp⟩ := H s rfl hr₀ h₁ hV hξ hnear
  have hLft := Hd s rfl h.one_le h.le_k hr₀ h₂ hV hξ u hU hX hnear
  obtain ⟨havg, hcorr⟩ := He s rfl h.one_le h.le_k hr₀ h₃ hV hξ u hU hX hnear
  rw [mul_pow, ← mul_assoc] at hT hp
  refine ⟨fun x ↦ u (s.fineBase x), T, p, ?_, ?_, ?_⟩
  · rw [one_mul, ChangeOfBase.grid_spacing_seq, ChangeOfBase.grid_spacing_seq, A.sp_zero]
    exact havg
  · rw [ChangeOfBase.grid_spacing_seq, ChangeOfBase.grid_spacing_seq, A.sp_zero]
    exact hT
  · intro (x : Site (Fine A)) hx μ
    rw [ChangeOfBase.grid_spacing_seq]
    refine ⟨(hp x hx μ).1, (hp x hx μ).2.1, ?_⟩
    rw [ChangeOfBase.grid_spacing_seq, A.sp_zero]
    refine Eq.trans ?_ (hp x hx μ).2.2
    simp only [transportDefect, Pi.sub_apply, Ad_sub, hLft x hx μ, hcorr x hx μ]

/-- Absorb the Schauder constant and the mesh error in the bound of
Supplement `lem:moved-image`, uniformly in the exponent. -/
private theorem imageSize_bound {β C D r : ℝ}
    (j : ℕ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    2 * (C * r ^ 2) * (a0 A / sp A.L A.k j) ^ (1 - β) +
      tensorDivergenceSize grid[A] j β 1 (D * r ^ 2) (a0 A / sp A.L A.k j) ≤
    imageSize A j β (2 * C + 2 ^ 24 * (1 + c0 * m1 * 20) * D) r := by
  have h₀ := hβ.1
  have h₁ := sub_pos.2 hβ.2
  have h₂ := c0_pos
  have h₃ : 0 < m1 := by unfold m1; positivity
  have h₄ := LocalLaplacian.CS_pos h₀ hβ.2
  have hx : 0 < a0 A / sp A.L A.k j := div_pos (a0_pos A) (Lattices.sp_pos A.Lpos j)
  set q := a0 A / sp A.L A.k j
  have hd : q ≤ q ^ (1 - β) := by
    rw [← A.a0_div_sp_mul_rpow]
    exact le_mul_of_one_le_right hx.le (Real.one_le_rpow
      (one_le_pow₀ (by exact_mod_cast A.Lpos)) h₀.le)
  have he : β * (1 - β) ≤ 1 := by nlinarith
  have hf : (1 + CS β) ≤ (1 + c0 * m1 * 20) / (β * (1 - β)) := by
    rw [le_div_iff₀ (by positivity), CS, add_mul, one_mul, mul_assoc]
    refine add_le_add he (mul_le_mul_of_nonneg_left ?_ (by positivity))
    field_simp
    linarith
  rw [tensorDivergenceSize, ChangeOfBase.grid_spacing_seq, ChangeOfBase.grid_spacing_seq,
    A.sp_zero, imageSize]
  calc
    _ ≤ 2 * (C / (β * (1 - β)) * r ^ 2) * q ^ (1 - β) +
        2 ^ 22 * ((1 + c0 * m1 * 20) / (β * (1 - β))) * (1 + 1) * (D * r ^ 2) *
          (q ^ (1 - β) + q ^ (1 - β)) := by
      have := le_div_self hC (by positivity : 0 < β * (1 - β)) he
      gcongr
    _ = _ := by ring

/-- The one-field estimate of Supplement `lem:moved-image`, quadratic in `αr + ρ` and
valid for each `0 < β < 1`. The forms `K` and `ψ` have their values in `𝔤` at the sites within one
step of `X`. The equation, the real values and the bound of `p` include the bonds whose second end
lies outside `X`. -/
theorem exists_pullForms_second_sub_current (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 28 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L →
      ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (Fine s.fine)}
        {αr ρ : ℝ}, IsRegularAverageSetting G s j X U αr → αr + ρ ≤ c →
      ∀ Z : Form1 N (Fine s.fine),
      RealFieldNumbersOn G s.fine (plusDomain A X) (j + 1) U ρ Z →
      ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 1 →
      (∃ E : BaseForms N A,
        (∀ μ, ∀ x ∈ fineSet A X,
          (s.realPull hG U Z).second (s.twoRunAverage U) μ x =
            current (aC A) hG ((s.realPull hG U Z).cfg (s.twoRunAverage U)) μ x +
              E.second (s.twoRunAverage U) μ x) ∧
        IsRealDivergenceFormsOn hG β X (s.twoRunAverage U) j (imageSize A j β C (αr + ρ)) E) ∧
      ∀ μ ν x, μ ≠ ν → (∃ x' ∈ fineSet A X, dinf x x' ≤ 1) →
        sp A.L A.k j ^ 2 *
          ‖curv (aC A) hG ((s.realPull hG U Z).cfg (s.twoRunAverage U)) μ ν x‖ ≤
            C * (αr + ρ) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_realPull_curvature_le hG hGc L hL
  obtain ⟨d, D, hd, hD, T⟩ := exists_transportDefect_frames hG hGc L hL
  obtain ⟨e, _, he, -, Hv⟩ := exists_realPull_values_near hG hGc L hL
  have := c0_pos
  have : 0 < m1 := by unfold m1; positivity
  refine ⟨min c (min d e), 2 * C + 2 ^ 24 * (1 + c0 * m1 * 20) * D,
    by positivity, by positivity, ?_⟩
  rintro A s rfl j X U αr ρ h hr Z hZ β hβ
  have H' := H s rfl h (le_min_iff.1 hr).1 Z hZ
  obtain ⟨hd', he'⟩ := le_min_iff.1 (le_min_iff.1 hr).2
  have Hv' := Hv s rfl h he' Z hZ
  have hρ := hZ.nonneg
  have hj := h.le_k
  have hV (b) (hb : b ∈ bondsIn (siteNbhd (finFine A X) 1)) :
      s.twoRunAverage U b.1 b.2 ∈ G.carrier := by
    obtain ⟨z, hz, hdist⟩ := mem_siteNbhd.1 (mem_bondsIn.1 hb).1
    obtain ⟨ν, hν⟩ := exists_ne b.1
    exact ((Hv' b.1 ν b.2 hν.symm ⟨z, mem_finFine.1 hz, hdist⟩).1 _ _ (plaqBond_1 _ _ _)).1
  obtain ⟨F, hF, hsize⟩ := exists_image_forms hG hL h.one_le hj
    (isUnion_cells_finFine hj h.isLocDomain) hV
    (by positivity : 0 ≤ D * (αr + ρ) ^ 2) hβ (T s rfl h hd' Z hZ)
  let V := s.twoRunAverage U
  let K := (s.realPull hG U Z).K - curv (aC A) hG ((s.realPull hG U Z).cfg V)
  have hKm (μ ν x) (hx : ∃ x' ∈ fineSet A X, dinf x x' ≤ 1) : K μ ν x ∈ G.lie := by
    refine (G.lieSubmodule hG).sub_mem (realPull_K_mem_lie h hG hZ.mem hx μ ν) ?_
    rcases eq_or_ne μ ν with rfl | hne
    · rw [curv_self]
      exact G.zero_mem_lie
    · exact curv_mem_lie_of_plaqBond hG (a0 A) fun κ z hz ↦
        have hz' := (Hv' μ ν x hne hx).1 κ z hz
        G.unitary _ (G.carrier.mul_mem (hz'.2.2 _) hz'.1)
  have hK := divergence_curvature_error (X := X) (K := K) (V := V) hG hj
    (fun b hb ↦ hV b (bondsIn_mono (subset_siteNbhd _ 1) hb))
    (by positivity : 0 ≤ C * (αr + ρ) ^ 2) hβ.1.le
    (fun μ ν x hx ↦ G.lie_subset_lieC (hKm μ ν x ⟨x, hx, by simp⟩))
    (fun μ ν x hx ↦ by
      have e := h.firstQ2_swap (K := (s.realForms hG U Z).K) (μ := μ) (ν := ν)
        (fun z _ ↦ congrFun (curv_antisymm _ hG _ μ ν) z) hx
      let W := (s.realPull hG U Z).cfg V
      change firstQ2 U (s.realForms hG U Z).K ν μ x - curv (aC A) hG W ν μ x =
        -(firstQ2 U (s.realForms hG U Z).K μ ν x - curv (aC A) hG W μ ν x)
      rw [e, curv_antisymm _ hG W μ ν, neg_sub_neg, neg_sub])
    (fun μ ν x hne hx ↦ (H' μ ν x hne ⟨x, hx, by simp⟩).1)
  have hb := imageSize_bound (A := A) (r := αr + ρ) j hC hD hβ
  have he : Ds2 (aC A) V K + F.second V =
      (BaseForms.second (S := A) { A := 0, K := K + F.K, ψ := F.ψ, p := F.p } V) := by
    have e := map_add (Ds2LinearMap (aC A) V) K F.K
    simp only [Ds2LinearMap_apply] at e
    funext μ x
    simp only [BaseForms.second, e, Pi.add_apply, add_assoc]
  refine ⟨⟨{ A := 0, K := K + F.K, ψ := F.ψ, p := F.p }, fun μ x hx ↦ ?_,
    { K_mem := fun μ ν x hx ↦ (G.lieSubmodule hG).add_mem (hKm μ ν x hx) (hsize.K_mem μ ν x hx)
      ψ_mem := hsize.ψ_mem
      p_mem := hsize.p_mem
      p_le := fun μ x hx ↦ (hsize.p_le μ x hx).trans ((le_add_of_nonneg_left hK.nonneg).trans hb)
      forms := ?_ }⟩, ?_⟩
  · rw [← he, second_realPull, add_assoc]
    simp only [Pi.add_apply, hF μ x hx]
    rfl
  · have hsum := (hK.add hsize.forms).mono_size hb
    rw [zero_add, zero_add, he] at hsum
    exact hsum
  · intro μ ν x hne hx
    exact (H' μ ν x hne hx).2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg (by linarith) (by positivity)) (add_nonneg h.nonneg hρ))

/-- The second increment of `eq:moved-forms` after pull-back is the difference of the
two real pull-backs. Only the equality on bonds of `X⁺` is needed, including for a
first end on the boundary of `X`. -/
private theorem pullForms_second_curvatureMove_sub (hG : G.LieInput) (F : BaseForms N s.fine)
    (B : Form1 N (Fine s.fine))
    (hW : EqOnBondsOf (fineSet s.fine (plusDomain A X)) ((F.curvatureMove hG U B).cfg U)
      (expMul (aC s.fine) B (F.cfg U))) (μ : Fin 4) (x : Site (Fine A)) (hx : x ∈ fineSet A X) :
    (s.pullForms U (s.torusLiftT U) (F.curvatureMove hG U B)).second (s.twoRunAverage U) μ x -
      (s.pullForms U (s.torusLiftT U) F).second (s.twoRunAverage U) μ x =
    (s.realPull hG U (F.curvatureMove hG U B).A).second (s.twoRunAverage U) μ x -
      (s.realPull hG U F.A).second (s.twoRunAverage U) μ x := by
  let M := F.curvatureMove hG U B
  let R := s.realForms hG U
  have hK (i l z) (hz : PlaqIn (fineSet s.fine (plusDomain A X)) i l z) :
      (M.K - F.K) i l z = ((R M.A).K - (R F.A).K) i l z := by
    rw [BaseForms.curvatureMove_K_sub]
    exact congrArg₂ (· - ·) (curv_congr_in _ hG hW.symm hz) rfl
  have hp (i z) (hz : IsInteriorBond s.fine (fineSet s.fine (plusDomain A X)) i z) :
      (M.p - F.p) i z = ((R M.A).p - (R F.A).p) i z := by
    have he := Ds2_congr_interior (U := U) (U' := U) (fun _ _ _ ↦ rfl)
      (fun κ ν w _ ↦ hK κ ν w) hz
    have hj := congrFun (congrFun (BaseForms.second_curvatureMove hG F U B) i) z
    have hj' : M.second U i z - F.second U i z =
        (R M.A).second U i z - (R F.A).second U i z := by
      rw [hj, second_realForms, second_realForms]
      simp only [Pi.add_apply, Pi.sub_apply, add_sub_cancel_left]
      rw [current_congr_interior hG hW.symm hz]
      rfl
    simp only [Ds2_sub, Pi.sub_apply] at he
    have hψ : M.ψ = F.ψ := rfl
    have hψ' : (R M.A).ψ = (R F.A).ψ := rfl
    simp only [BaseForms.second, hψ, hψ'] at hj'
    simp only [Pi.sub_apply]
    linear_combination (norm := abel) hj' - he
  obtain ⟨y, rfl⟩ := Site.cast_surjective toA x
  have hQ (i l w) (hw : dinf w (y.cast toA) ≤ 1) :
      firstQ2 U (M.K - F.K) i l w = firstQ2 U ((R M.A).K - (R F.A).K) i l w := by
    obtain ⟨v, rfl⟩ := Site.cast_surjective toA w
    exact firstQ2_apply_congr (y := v) U fun d hd ↦ hK _ _ _
      (plaqIn_mono s.fine plusCollar_subset
        (plaqIn_plusCollar_of_offset (y := v) ⟨_, hx, hw⟩ hd i l))
  unfold realPull
  have e (P Q : BaseForms N s.fine) := congrFun (congrFun
    (pullForms_second_sub (s := s) U (s.torusLiftT U) P Q (s.twoRunAverage U)) μ) (y.cast toA)
  simp only [Pi.sub_apply] at e
  rw [e, e]
  simp only [Pi.add_apply, torusLiftT_apply_cast]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun ν _ ↦ ?_
    split_ifs
    · unfold Dbw
      dsimp [M, R] at hQ
      rw [hQ ν μ _ (dinf_sub_unit _ ν), hQ ν μ _ (by simp)]
    · rfl
  · rw [BaseForms.curvatureMove_ψ_sub]
    simp only [realForms, sub_zero]
  · exact straightLiftT_congr_form (h := hS A) (m := A.mT) (k := A.k + 1)
      (Nat.succ_pos _) U y (fun i z hz ↦ hp i z
        (isInteriorBond_of_dinf_up_add_two_le (mem_coarseSites.2 hx) i
          ((Nat.add_le_add_right hz 2).trans (by omega)))) μ

/-- Supplement `lem:moved-image` for the forms of `lem:moved-families` at one real parameter: the
pulled second entries of the two endpoints of a move differ by the difference of the currents of
the two pulled configurations `V₁`, `V₂` and by `f_{𝔰_δ}`. The forms `𝔰_δ` have their values in `𝔤`
(`IsRealDivergenceFormsOn`), and the curvature is bounded for both configurations. The hypotheses
are the two field bounds of each endpoint and the size of the move on `X⁺`.

The field `𝐀ᴾ` of the source, with `V₂ = e^{ia₀𝐀ᴾ}V₁`, and the second entry as that of the moved
pair by `𝐀ᴾ` are in `exists_pullForms_second_eq_movedSecond`. -/
theorem exists_pullForms_second_movedPair_sub (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 28 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L →
      ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (Fine s.fine)}
        {αr ρ : ℝ}, IsRegularAverageSetting G s j X U αr → αr + ρ ≤ c →
      ∀ (F : BaseForms N s.fine) (B : Form1 N (Fine s.fine)),
      sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X) B ≤ 1 / 8 →
      (∀ Z ∈ ({F.A, (F.curvatureMove hG U B).A} : Set (Form1 N (Fine s.fine))),
        RealFieldNumbersOn G s.fine (plusDomain A X) (j + 1) U ρ Z) →
      ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 1 →
      (∃ E : BaseForms N A,
        (∀ μ, ∀ x ∈ fineSet A X,
          (s.pullForms U (s.torusLiftT U) (F.curvatureMove hG U B)).second (s.twoRunAverage U) μ x =
            (s.pullForms U (s.torusLiftT U) F).second (s.twoRunAverage U) μ x +
            (current (aC A) hG
              ((s.realPull hG U (F.curvatureMove hG U B).A).cfg (s.twoRunAverage U)) μ x -
              current (aC A) hG ((s.realPull hG U F.A).cfg (s.twoRunAverage U)) μ x) +
            E.second (s.twoRunAverage U) μ x) ∧
        IsRealDivergenceFormsOn hG β X (s.twoRunAverage U) j (imageSize A j β C (αr + ρ)) E) ∧
      ∀ Z ∈ ({F.A, (F.curvatureMove hG U B).A} : Set (Form1 N (Fine s.fine))),
      ∀ μ ν x, μ ≠ ν → (∃ x' ∈ fineSet A X, dinf x x' ≤ 1) →
        sp A.L A.k j ^ 2 *
          ‖curv (aC A) hG ((s.realPull hG U Z).cfg (s.twoRunAverage U)) μ ν x‖ ≤
            C * (αr + ρ) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_pullForms_second_sub_current hG hGc L hL
  refine ⟨min c (1 / 8), C + C, by positivity, by positivity, ?_⟩
  intro A s hL' j X U αr ρ h hr F B hB hZ β hβ
  obtain ⟨hrc, hr₁⟩ := le_min_iff.1 hr
  have hF := hZ F.A (by simp)
  have H' (Z) (hz : Z ∈ ({F.A, (F.curvatureMove hG U B).A} : Set (Form1 N (Fine s.fine)))) :=
    H s hL' h hrc Z (hZ Z hz) hβ
  obtain ⟨E, hE, he⟩ := (H' F.A (by simp)).1
  obtain ⟨D, hD, hd⟩ := (H' (F.curvatureMove hG U B).A (by simp)).1
  have hsum : imageSize A j β (C + C) (αr + ρ) =
      imageSize A j β C (αr + ρ) + imageSize A j β C (αr + ρ) := by
    simp only [imageSize, add_div, add_mul]
  rw [hsum]
  refine ⟨⟨D.comb (-1) E, fun μ x hx ↦ ?_, hd.comb_neg_one he⟩, ?_⟩
  · have hp := F.pairOn_curvatureMove (U := U) hG hB (hF.sup.trans (by linarith [h.nonneg]))
    have e := pullForms_second_curvatureMove_sub hG F B
      (fun i z hz ↦ congrArg (fun P ↦ P.1 ⟨(i, z), hz⟩) hp) μ x hx
    rw [hE μ x hx, hD μ x hx] at e
    rw [BaseForms.second_comb, neg_one_smul, ← sub_eq_add_neg, sub_eq_iff_eq_add'.mp e]
    abel
  · intro Z hz μ ν x hμν hx
    exact ((H' Z hz).2 μ ν x hμν hx).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hC) (add_nonneg h.nonneg hF.nonneg))

end Lattices.SeqDom.IsLocalShift

end CoreLean
