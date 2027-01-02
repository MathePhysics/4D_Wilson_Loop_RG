module

import CoreLean.CriticalSequence
import CoreLean.GWB2c
public import CoreLean.SFDirichletOps
public import CoreLean.WilsonLoop.Core.DataShellGeometry
public import CoreLean.WilsonLoop.Core.ScalarDefect
public import CoreLean.WilsonLoop.Core.ShellReduction
public import CoreLean.WilsonLoop.Core.StraightLiftBounds
public import CoreLean.WilsonLoop.Core.SummationNumbers
import CoreLean.WilsonLoop.Core.DeterminingSet
import CoreLean.WilsonLoop.Core.DirichletOperatorInverse

/-!
# The Galerkin error of the one-form propagators

## Main definitions

* `formGalerkinError` uses the cut average and the transpose of the corrected lift.
* `HasCompressedFormSources` expresses the bilinear defect on the range of the
  fine compression. `HasFormGalerkinEstimates` supplies the two propagator estimates.
* `OnLocalCubes` is the family of cubes of the two local sequences. `OnGalerkinCubes`
  restricts it to the enlargements of Core `def:walk-cubes`(ii).

## Main statements

* `formGalerkin_of_formDefect` reduces the estimate to the compressed defect sources.

## Implementation notes

The Dirichlet domains `s.dir` and `D` are proper. We use `DeltaAD` and `GsD`, whose
inverses are taken on the forms which vanish outside them (Core `def:operators`(iii), (iv)).
Use the determining blocks of B, with the shell number shifted down by one.
The distance in the kernel is always that of A, also for centres outside A.
We combine the three sources into a single site field with the product norm.
The zeroth order component includes the shell spacing. This puts its inverse
spacing in the test against a propagator row, as in [WL] `eq:lift-tails`.

## References

Supplement `def:two-local-sequences`, `lem:form-lift`, `prop:form-defect`,
`prop:form-galerkin`, [WL] `lem:galerkin`, `lem:shell-reduction`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages
  ConcretePairing PairConcrete SFBounds SmallFieldBlocks SmallFieldDecay RetainedSmallField
  WalkLocal WilsonLoop CompressedInverse Real

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift) {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)
local notation "B" => s.fine
local notation "I" => (detB s.fine.toDomSeq)
local notation "A₁" => Form1 N (SequenceAverages.N0 S)
local notation "B₁" => Form1 N (nn (hS S) S.mT (S.k + 1) 0)

/-- Run A's distance between determining points of B ([WL] `lem:shell-reduction`). -/
def formDist (y w : I) : ℝ := S.toContSeq.dd (s.fine.ef y) (s.fine.ef w)

/-- The shell number of a determining point of B (Supplement `def:two-local-sequences`). -/
def formShell (w : I) : ℤ := (s.fine.toDomSeq.sc w : ℤ) - 1

/-- The spacing on a shell, including the extra one (Supplement `def:two-local-sequences`). -/
def formSpacing (w : I) : ℝ := sp S.L (S.k + 1) (s.fine.toDomSeq.sc w)

/-- A block of B as an input set for [WL] `eq:shell-reduction-general`. -/
def fineSites (w : I) : Set (Site (SequenceAverages.N0 B)) :=
  ↑(Blk s.fine.toDomSeq (s.fine.toDomSeq.sc w) w)

/-- A's output blocks in B's indices ([WL] `eq:shared-shells`), empty on shell `-1`. -/
def sharedSites (w : I) : Set (Site (SequenceAverages.N0 S)) :=
  {x | ∃ y ∈ BD S s.dir, S.ef y = s.fine.ef w ∧ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y}

/-- The layer of B above a shared point ([WL] `eq:shared-shells`). -/
theorem fine_scale (z : Tor (ellT S.L S.mT)) (hz : z ∈ s.E) :
    s.fine.toContSeq.D.scale z = S.toContSeq.D.scale z + 1 := by
  have hz' := S.toContSeq.D.mem_scale z
  rw [S.D_Ω, S.D_Ω] at hz'
  refine s.fine.toContSeq.D.scale_eq (Nat.succ_le_succ (S.toContSeq.D.scale_le z)) ?_ ?_
  · rw [s.fine.D_Ω]
    rcases Nat.eq_zero_or_pos (S.toContSeq.D.scale z) with h | h
    · rw [h]; exact hz
    · rw [s.fine_Ω_succ h]
      exact hz'.1
  · rw [s.fine.D_Ω, s.fine_Ω_succ (Nat.succ_pos _)]
    exact hz'.2

/-- A's numbering gives index `-1` to B's extra layer ([WL] `eq:shared-shells`). -/
theorem formShell_eq (w : I) : s.formShell w = S.dataIndex s.E (s.fine.ef w) := by
  rw [formShell, s.fine.sc_eq]
  by_cases hw : s.fine.ef w ∈ s.E
  · rw [S.dataIndex_of_mem _ hw, s.fine_scale _ hw]
    simp
  · rw [S.dataIndex_of_notMem _ hw, s.fine.toContSeq.D.scale_eq (Nat.zero_le _)
      (by rw [s.fine.D_Ω, s.fine.Ω_zero]; trivial)
      (by rw [s.fine.D_Ω]; exact hw)]
    simp

private theorem form_separation (w) (hw : w ∉ s.E) (z) (hz : z ∈ S.Ω 1) :
    S.toContSeq.RM * sp S.L S.k 0 < dist z w := by
  have hk : 0 < S.k := Nat.pos_of_ne_zero fun h ↦ by
    have ht := S.Ω_top 1 (by omega)
    rw [ht] at hz
    exact hz
  rw [dist_comm]
  exact (s.sep hk ⟨w, hw⟩ ⟨z, hz⟩).trans_le (setDist_le hw hz)

/-- The crossing estimate in [WL] `lem:shell-reduction`, with one full width
between the complement of the cut and A's first positive layer. -/
theorem isShellDist_form :
    IsShellDist s.formDist s.formShell S.toContSeq.RM := by
  have hd := S.isShellDist_dataIndex s.E s.form_separation
  refine ⟨fun _ _ ↦ hd.nonneg _ _, fun _ _ _ ↦ hd.triangle _ _ _, ?_⟩
  intro x y
  rw [s.formShell_eq, s.formShell_eq]
  exact hd.crossing _ _

/-- The finer weight outside A can only increase the length of each path of the torus
([WL] `lem:shell-reduction`). -/
theorem dd_le_fine_dd (w v : Tor (ellT S.L S.mT)) :
    S.toContSeq.dd w v ≤ s.fine.toContSeq.dd w v := by
  have hw (x : Tor (ellT S.L S.mT)) :
      S.toContSeq.D.weight x ≤ s.fine.toContSeq.D.weight x := by
    by_cases hx : x ∈ s.E
    · rw [DomainData.weight, DomainData.weight, s.fine_scale x hx, S.D_a, s.fine.D_a]
      exact le_of_eq (congrArg Inv.inv (S.sp_shift _).symm)
    · have h := s.fine.toContSeq.D.scale_eq (Nat.zero_le _)
        (z := x) (by rw [s.fine.D_Ω, s.fine.Ω_zero]; trivial)
        (by rw [s.fine.D_Ω]; exact hx)
      refine (S.toContSeq.D.weight_le x).trans ?_
      rw [DomainData.weight, h, S.D_a, ← S.sp_shift, ← s.fine.D_a]
      exact inv_anti₀ s.fine.toContSeq.D.a_pos
        (s.fine.toContSeq.D.a_mono _ _ (Nat.zero_le _))
  refine ENNReal.toReal_mono (wdist_ne_top _ _ _) (iInf_mono fun p ↦ ?_)
  exact MeasureTheory.lintegral_mono fun t ↦
    mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hw _)) (by positivity)

/-- [WL] `lem:shell-reduction`, last assertion, between determining points of B. -/
theorem formDist_le (w v : I) : s.formDist w v ≤ s.fine.dF w v :=
  s.dd_le_fine_dd _ _

/-- The finer-lattice sum, also for a centre in shell `-1` (Supplement
`lem:shell-composition`). -/
theorem sum_formDist_le {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hW : summationR1 S.L (1 / 3) r ≤ S.toContSeq.RM) (w : I) :
    ∑ v : I, exp (-(1 / 3 * r * s.formDist w v)) ≤
      2 * (S.L : ℝ) ^ 4 * summationC1 S.L (1 / 3) r := by
  let F (z : Tor (ellT S.L S.mT)) := exp (-(r / 3 * S.toContSeq.dd (s.fine.ef w) z))
  rw [show 1 / 3 * r = r / 3 by ring]
  refine (Finset.sum_coe_sort _ (fun x ↦ F (s.fine.ef x))).trans_le ?_
  rw [s.fine.sum_detB_ef F]
  refine S.sum_finer_le s.E s.form_separation hr hr' hW le_rfl ?_
    ((s.fine.mem_detB_iff w).mp w.2)
  intro z hz
  obtain ⟨j, hj, hΓ⟩ := s.fine.mem_BF.mp hz
  cases j with
  | zero => exact Or.inr ⟨hΓ.1.2, hΓ.2⟩
  | succ j =>
    rw [s.fine_Γ_succ] at hΓ
    exact Or.inl (S.mem_BF.mpr ⟨j, Nat.le_of_succ_le_succ hj, hΓ.1⟩)

/-- Each determining point of A is one of B, also outside the cut ([WL] `eq:shared-shells`). -/
theorem exists_fine_index {y : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) :
    ∃ w : I, s.fine.ef w = S.ef y := by
  obtain ⟨j, hj, hΓ⟩ := S.mem_BF.mp ((S.mem_detB_iff y).mp hy)
  have hm : S.ef y ∈ s.fine.toContSeq.BF := by
    by_cases he : S.ef y ∈ s.E
    · exact s.fine.mem_BF.mpr ⟨j + 1, Nat.succ_le_succ hj, (s.fine_Γ_succ _).symm ▸ ⟨hΓ, he⟩⟩
    have hj₀ : j = 0 := by
      by_contra h
      exact he (s.sub (S.Ω_anti (Nat.one_le_iff_ne_zero.2 h) hΓ.1.1))
    have ht : S.ef y ∈ s.fine.TL 1 := by
      rw [s.fine_TL_succ, ← hj₀]
      exact hΓ.1.2
    refine s.fine.mem_BF.mpr ⟨0, Nat.zero_le _, ⟨trivial, ?_⟩, he⟩
    exact lat_subset (sp_sub (L := s.fine.L) (k := s.fine.k) 1 1 le_rfl) ht
  rw [← s.fine.image_detB] at hm
  obtain ⟨w, hw, hw'⟩ := Finset.mem_image.mp hm
  exact ⟨⟨w, hw⟩, hw'⟩

/-- A retained coarse block has a fine centre with the same position, shifted shell
and spacing in Supplement `def:two-local-sequences`. -/
theorem exists_fine_center (y : BD S s.dir) :
    ∃ w : I, s.fine.ef w = S.ef y ∧ s.formShell w = S.toDomSeq.sc y ∧
      s.formSpacing w = sp S.L S.k (S.toDomSeq.sc y) := by
  obtain ⟨hy, hD⟩ := (mem_BD S).mp y.2
  have he : S.ef y ∈ s.E := hD y (by
    simpa only [(mem_detB_iff_bc_eq _ _).mp hy] using mem_blk_bc S y)
  obtain ⟨w, hw'⟩ := s.exists_fine_index hy
  have hj' : s.fine.toDomSeq.sc w = S.toDomSeq.sc y + 1 := by
    rw [s.fine.sc_eq, S.sc_eq, hw', s.fine_scale _ he]
  refine ⟨w, hw', ?_, ?_⟩
  · simp [formShell, hj']
  · exact (congrArg (sp S.L (S.k + 1)) hj').trans (S.sp_shift _)

/-- The spacing for [WL] `lem:shell-reduction` in terms of the shifted shell. -/
theorem formSpacing_eq (w : I) :
    s.formSpacing w = (S.L : ℝ) ^ (s.formShell w : ℝ) * eta S.L S.k := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  simp only [formSpacing, formShell, sp, eta, Int.cast_sub, Int.cast_natCast, Int.cast_one,
    rpow_sub hL, rpow_natCast, rpow_one, pow_succ]
  field_simp

variable (hG : G.LieInput) (U : Config N (nn (hS S) S.mT (S.k + 1) 0))
  (D : Set (Site (SequenceAverages.N0 s.fine)))

local notation "e₀" => nn_succ_succ (hS S) S.mT S.k 0
local notation "cut" => fun z ↦ Site.cast e₀ z ∈ s.dir

/-- The lift in Supplement `lem:form-lift`(ii), with A's coordinates. -/
def firstFormLift (X : A₁) : B₁ :=
  straightLift U (Nat.succ_pos S.k) cut ((Form1.castₗ e₀).symm X)

/-- The cut transpose of Supplement `lem:form-lift`(ii), in run A's coordinates. -/
def firstLiftT : B₁ →ₗ[ℂ] A₁ :=
  (Form1.restrictOn (· ∈ s.dir)).toLinearMap ∘ₗ (Form1.castₗ e₀).toLinearMap ∘ₗ
    straightLiftT U (Nat.succ_pos S.k) cut

private theorem restrict_cast {m n : ℕ} [NeZero m] [NeZero n] (e : m = n)
    (Ω : Set (Site n)) (X : Form1 N m) :
    Form1.restrictOn (· ∈ Ω) (Form1.castₗ e X) =
      Form1.castₗ e (Form1.restrictOn (fun z ↦ z.cast e ∈ Ω) X) := by
  subst e
  rfl

/-- The local right inverse of Supplement `lem:form-lift`(ii) on the retained bonds. -/
theorem firstQ_firstFormLift
    (hN : ∀ ν z, (ν, z) ∈ Form1.bondsIn cut →
      ‖((2 * hS S + 1 : ℕ) : ℂ) • faceN U ν z (Nat.succ_pos S.k) - 1‖ ≤ 1 / 8)
    (X : A₁) (hX : Form1.restrictOn (· ∈ s.dir) X = X) :
    Form1.restrictOn (· ∈ s.dir) (firstQ U (s.firstFormLift U X)) = X := by
  have hn : 4 * hS S + 4 ≤ SequenceAverages.N0 B :=
    RetainedUnit.four_h_le_nn B (Nat.succ_pos S.k)
  have hc : Form1.restrictOn cut ((Form1.castₗ e₀).symm X) = (Form1.castₗ e₀).symm X := by
    apply (Form1.castₗ e₀).injective
    rw [← restrict_cast, LinearEquiv.apply_symm_apply, hX]
  rw [firstQ_apply, firstFormLift, restrict_cast e₀ s.dir,
    Qstep_straightLift_eq U (Nat.succ_pos S.k) hn cut hN _ hc, LinearEquiv.apply_symm_apply]

private theorem cut_piF1 (X : A₁) :
    Form1.restrictOn (· ∈ s.dir) (piF1 hG s.dir X) = piF1 hG s.dir X := by
  apply Form1.restrictOn_eq_self
  intro μ x hx
  simp [piF1, show x ∉ bondsOf s.dir μ from hx]

variable [NeZero N]

/-- Weighted transpose on the compressed space, Supplement `lem:form-lift`(ii). -/
theorem pairForm1_firstLiftT (X : A₁) (g : B₁) :
    pairForm1 (aC S) (piF1 hG s.dir X) (s.firstLiftT U g) =
      pairForm1 (aC B) (s.firstFormLift U (piF1 hG s.dir X)) g := by
  have ha : aC S = aC B * ((2 * hS S + 1 : ℕ) : ℂ) := by
    have hl : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    rw [← L_eq S, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    change eta S.L S.k = eta S.L (S.k + 1) * S.L
    rw [eta, eta, pow_succ]
    field_simp
  have hcut (Y : A₁) : piF1 hG s.dir (Form1.restrictOn (· ∈ s.dir) Y) = piF1 hG s.dir Y := by
    funext μ x
    by_cases hx : x ∈ bondsOf s.dir μ
    · simp [piF1, hx, Form1.restrictOn_apply_of_mem _ (show (μ, x) ∈
        Form1.bondsIn (· ∈ s.dir) from hx)]
    · simp [piF1, hx]
  rw [firstLiftT, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    CriticalSequence.piF1_symm, hcut, ← CriticalSequence.piF1_symm,
    LinearMap.comp_apply, LinearEquiv.coe_coe, pairForm1_symm, firstFormLift,
    pairForm1_symm (aC B), ← pairForm1_straightLiftT U (Nat.succ_pos S.k) cut]
  rw [← ha]
  generalize straightLiftT U (Nat.succ_pos S.k) cut g = Y
  have he (Z : A₁) :
      pairForm1 (aC S) (Form1.castₗ e₀ Y) Z = pairForm1 (aC S) Y ((Form1.castₗ e₀).symm Z) := by
    obtain ⟨Z, rfl⟩ := (Form1.castₗ e₀).surjective Z
    rw [LinearEquiv.symm_apply_apply]
    exact pairForm1_cast_cast e₀ _ _ _
  exact he _

local notation "V" => firstAverage (fun _ ↦ True) logM U
local notation "GA" => GsD S hG (fun _ ↦ True) logM V 1 s.dir (aC_ne S)
local notation "GB" => GsD B hG (fun _ ↦ True) logM U 1 D (aC_ne B)

/-- The operator of Supplement `prop:form-galerkin`, with the propagators `GsD` of
the two Dirichlet domains. Sites come first in a block
test, with the supremum over the four directions in the fibre norm. -/
def formGalerkinError (g : Site (SequenceAverages.N0 B) → Fin 4 → Mat) :
    Site (SequenceAverages.N0 S) → Fin 4 → Mat :=
  Function.swap (Form1.restrictOn (· ∈ s.dir) (firstQ U (GB (Function.swap g))) -
    GA (s.firstLiftT U (Function.swap g)))

local notation "OA" => DeltaAD S hG (fun _ ↦ True) logM V 1 s.dir (aC_ne S)
local notation "OB" => DeltaAD B hG (fun _ ↦ True) logM U 1 D (aC_ne B)
local notation "PA" => piF1 hG s.dir
local notation "PB" => piF1 hG D
local notation "P" => fun X ↦ Form1.restrictOn (· ∈ s.dir) (firstQ U X)
local notation "Src" => Mat × (Fin 4 → Fin 4 → Mat) × (Fin 4 → Mat)

/-- Supplement `prop:form-defect` on compressed one-forms. The three
components at a site are `s₂`, `s₁`, `ℓ s₀`. The fixed map `R` represents the
source pairing on B. In [WL] `eq:weighted-shell-norm` the supremum runs over
B's blocks with the extended distance of A. -/
def HasCompressedFormSources (β δ₀ K : ℝ) (u : B₁ → I → ℝ)
    (R : (Site (SequenceAverages.N0 B) → Src) →ₗ[ℂ] B₁) : Prop :=
  ∀ A : B₁, PB A = A → ∃ f,
    (∀ F, PB F = F →
      pairForm1 (aC S) (P F) (OA (P A)) - pairForm1 (aC B) F (OB A) =
        pairForm1 (aC B) F (R f)) ∧
    ∀ w x, x ∈ s.fineSites w →
      ‖f x‖ ≤ K * shellWeight S.L β (s.formShell w) *
        weightedShellNorm s.formDist s.formSpacing (δ₀ / 81) (u A) w

/-- Analytic inputs to [WL] `lem:shell-reduction` on the two local sequences.
The last estimate is `eq:lift-tails` applied to the rows of the A propagator,
with the row bound inserted. The sum may include the extra shell since its
terms are nonnegative. -/
structure HasFormGalerkinEstimates (δ₀ K : ℝ) (u : B₁ → I → ℝ)
    (R : (Site (SequenceAverages.N0 B) → Src) →ₗ[ℂ] B₁) : Prop where
  /-- Invertibility on A's compressed one-forms. -/
  unitA : IsUnit (ckern PA OA)
  /-- Invertibility on B's compressed one-forms. -/
  unitB : IsUnit (ckern PB OB)
  /-- The cut average maps the compressed spaces into one another. -/
  average (A) : PB A = A → PA (P A) = P A
  /-- The lift preserves the support and Lie constraints. -/
  lift (X) : PB (s.firstFormLift U (PA X)) = s.firstFormLift U (PA X)
  /-- The diagonal face estimate of Supplement `lem:form-lift`(i). -/
  face (ν z) : (ν, z) ∈ Form1.bondsIn cut →
    ‖((2 * hS S + 1 : ℕ) : ℂ) • faceN U ν z (Nat.succ_pos S.k) - 1‖ ≤ 1 / 8
  /-- Local regularity on B's blocks before weighting. -/
  local_bound (w : I) (g : Site (SequenceAverages.N0 B) → Fin 4 → Mat) :
    Function.support g ⊆ s.fineSites w → ∀ v : I,
    u (GB (Function.swap g)) v ≤ K * ‖g‖ * s.formSpacing v * exp (-(δ₀ * s.fine.dF v w))
  /-- The lifted row estimate, before summing the exponential tails. -/
  lift_bound : HasBlockKernelBound s.sharedSites s.fineSites
    (fun f ↦ Function.swap (GA (s.firstLiftT U (R f)))) (fun y w ↦
      K * ∑ v : I, exp (-(δ₀ * s.formDist v w)) *
        ((s.formSpacing y + s.formSpacing y ^ 2 / s.formSpacing w) *
          exp (-(δ₀ * s.formDist y v))))

/-- [WL] `eq:galerkin-coarse` on compressed one-forms. Use the inverse only
on the range of each compression. -/
private theorem formGalerkinError_eq {β δ₀ K : ℝ} {u R}
    (h : s.HasFormGalerkinEstimates hG U D δ₀ K u R)
    (hdef : s.HasCompressedFormSources hG U D β δ₀ K u R)
    (g : Site (SequenceAverages.N0 B) → Fin 4 → Mat) :
    ∃ f, s.formGalerkinError hG U D g = Function.swap (GA (s.firstLiftT U (R f))) ∧
      ∀ w x, x ∈ s.fineSites w →
        ‖f x‖ ≤ K * shellWeight S.L β (s.formShell w) *
          weightedShellNorm s.formDist s.formSpacing (δ₀ / 81)
            (u (GB (Function.swap g))) w := by
  let g' : B₁ := Function.swap g
  have hg : PB (GB g') = GB g' := P_cinv (piF1_idem hG D) _
  obtain ⟨f, heq, hf⟩ := hdef _ hg
  have hGB := (GsD_inverse B hG U 1 D (fun _ ↦ True) logM (aC_ne B) h.unitB g').1
  have hpair : PA (OA (P (GB g')) - s.firstLiftT U g') = PA (s.firstLiftT U (R f)) := by
    apply sub_eq_zero.mp
    refine (pairForm1_nondegenerate (a0_pos S)).2 _ fun X ↦ ?_
    rw [map_sub, ← CriticalSequence.piF1_symm, ← CriticalSequence.piF1_symm,
      map_sub, s.pairForm1_firstLiftT, s.pairForm1_firstLiftT]
    have hβ := heq _ (h.lift X)
    have hi := s.firstQ_firstFormLift U h.face _ (s.cut_piF1 hG X)
    have hproj (v : Form1 N (SequenceAverages.N0 B)) :
        pairForm1 (aC B) (s.firstFormLift U (PA X)) (PB v) =
          pairForm1 (aC B) (s.firstFormLift U (PA X)) v := by
      exact (CriticalSequence.piF1_symm hG D _ _ _).symm.trans
        (congrArg (fun Y ↦ pairForm1 (aC B) Y v) (h.lift X))
    have htest := (hproj (OB (GB g'))).symm.trans
      ((congrArg (pairForm1 (aC B) (s.firstFormLift U (PA X))) hGB).trans (hproj g'))
    have hq := congrArg (fun Y ↦ pairForm1 (aC S) Y (OA (P (GB g')))) hi
    exact sub_eq_zero.mpr ((congrArg₂ (· - ·) hq htest).symm.trans hβ)
  have hGA := (GsD_inverse S hG V 1 s.dir (fun _ ↦ True) logM (aC_ne S) h.unitA (P (GB g'))).2
  rw [h.average _ hg] at hGA
  have hm (v : A₁) : GA (PA v) = GA v := cinv_P (piF1_idem hG s.dir) v
  have hh := congrArg GA hpair
  rw [hm, hm, map_sub, hGA] at hh
  exact ⟨f, congrArg Function.swap hh, hf⟩

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

/-- A sufficient constant in [WL] `eq:shell-reduction-general` for the
combined source, using the finer-lattice sum on both legs. -/
def formGalerkinConst (L : ℕ) (β r K : ℝ) : ℝ :=
  (L : ℝ) ^ (max β (1 - β)) * (2 * (L : ℝ) ^ 4 * summationC1 L (1 / 3) r) *
    (K * (2 * (L : ℝ) ^ 4 * summationC1 L (1 / 3) r)) * (K * K) * (1 + 1)

/-- The rate of Supplement `prop:form-galerkin` with `δ𝓛 = δ₀` as in
`lem:form-lift`(iii). -/
def formGalerkinRate (δ₀ : ℝ) : ℝ := min (δ₀ / 81) (δ₀ / 2)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {s : S.IsLocalShift}
  {U : Config N (SequenceAverages.N0 s.fine)} {D : Set (Site (SequenceAverages.N0 s.fine))}
  {hG : G.LieInput}

open Lattices.SeqDom.IsLocalShift

/-- The two legs of [WL] `eq:shell-reduction-general` with one product fibre
for the three sources. This is the analytic part of `shell_reduction` without
its ambient inverse identities, which fail for compressed propagators. -/
private theorem norm_liftedSource_le {F : Type} [NormedAddCommGroup F] [Module ℂ F]
    {E : Type} [NormedAddCommGroup E] [Module ℂ E]
    {T : (Site (SequenceAverages.N0 s.fine) → F) →ₗ[ℂ] Site (SequenceAverages.N0 S) → E}
    {β δ₀ K M : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ₀ ∈ Set.Ioc (0 : ℝ) 1)
    (hK : 0 < K) (hM : 0 ≤ M)
    (hW : summationR1 S.L (1 / 3) (formGalerkinRate δ₀) ≤ S.toContSeq.RM)
    (hlog : (2 + β) * log S.L ≤ 2 / 3 * formGalerkinRate δ₀ * S.toContSeq.RM)
    (hT : HasBlockKernelBound s.sharedSites s.fineSites T (fun y w ↦
      K * ∑ v, exp (-(δ₀ * s.formDist v w)) *
        ((s.formSpacing y + s.formSpacing y ^ 2 / s.formSpacing w) *
          exp (-(δ₀ * s.formDist y v)))))
    {y z : detB s.fine.toDomSeq} {u : ↥(detB s.fine.toDomSeq) → ℝ}
    (hu : ∀ v, u v ≤ K * M * s.formSpacing v * exp (-(δ₀ * s.fine.dF v z)))
    {f : Site (SequenceAverages.N0 s.fine) → F}
    (hf : ∀ w x, x ∈ s.fineSites w →
      ‖f x‖ ≤ K * shellWeight S.L β (s.formShell w) *
        weightedShellNorm s.formDist s.formSpacing (δ₀ / 81) u w)
    {x} (hx : x ∈ s.sharedSites y) :
    ‖T f x‖ ≤ formGalerkinConst S.L β (formGalerkinRate δ₀) K *
      (S.L : ℝ) ^ (-β * s.formShell y) * s.formSpacing y ^ 2 *
      exp (-(formGalerkinRate δ₀ / 3 * s.formDist y z)) * M := by
  let r := formGalerkinRate δ₀
  let c := 2 * (S.L : ℝ) ^ 4 * summationC1 S.L (1 / 3) r
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hδ₀ := hδ.1
  have hr : 0 < r := by unfold r formGalerkinRate; positivity
  have hr₁ : r ≤ δ₀ / 81 := min_le_left ..
  have hr₂ : r ≤ δ₀ / 2 := min_le_right ..
  have hgf : δ₀ / 81 ≤ δ₀ := div_le_self hδ₀.le (by norm_num)
  have hd := s.isShellDist_form
  have hsum := s.sum_formDist_le hr (hr₁.trans (hgf.trans hδ.2)) hW
  have htail (w) : ∑ v, exp (-(δ₀ / 2 * s.formDist v w)) ≤ c := by
    refine le_trans (Finset.sum_le_sum fun v _ ↦ ?_) (hsum w)
    rw [show s.formDist v w = s.formDist w v by
      unfold formDist Summation.ContSeq.dd; rw [wdist_comm]]
    have hthird : 1 / 3 * r ≤ r := mul_le_of_le_one_left hr.le (by norm_num)
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (hthird.trans hr₂) (hd.nonneg w v)))
  have hℓ (v) : 0 < s.formSpacing v := SeqDom.sp_pos S.Lpos _
  let t := fun a b ↦ s.formSpacing a + s.formSpacing a ^ 2 / s.formSpacing b
  have ht (a b) : 0 ≤ t a b := add_nonneg (hℓ a).le (div_nonneg (sq_nonneg _) (hℓ b).le)
  have hrow := HasBlockKernelBound.of_lift_tails (t := Finset.univ)
    (row := fun a b v ↦ t a b * exp (-(δ₀ * s.formDist a v))) hT hd
    hδ₀.le le_rfl hK.le zero_le_one ht (fun _ _ ↦ le_rfl)
    (fun _ _ _ ↦ by rw [one_mul]) htail
  rw [mul_one] at hrow
  have hs (w x) (hw : x ∈ s.fineSites w) :
      ‖f x‖ ≤ K * K * M * shellWeight S.L β (s.formShell w) * s.formSpacing w *
        exp (-(δ₀ / 81 * s.formDist w z)) := by
    have hwu := weightedShellNorm_le hd s.formDist_le hℓ (mul_nonneg hK.le hM)
      (by positivity : 0 ≤ δ₀ / 81) hgf hu w
    refine (hf w x hw).trans ((mul_le_mul_of_nonneg_left hwu
      (mul_nonneg hK.le (shellWeight_nonneg (zero_le_one.trans hL)))).trans_eq ?_)
    ring
  have hc : 0 ≤ c := mul_nonneg (by positivity) (summationC1_nonneg ..)
  have hkc := mul_nonneg hK.le hc
  have hkm := mul_nonneg (mul_nonneg hK.le hK.le) hM
  have hbound := hrow.norm_le_of_defect (s := f) (y' := z)
    (fun x ↦ ⟨⟨bc _ x, bc_mem_detB s.fine x⟩, mem_blk_bc s.fine x⟩)
    hd (fun _ _ ↦ le_rfl) hr.le hr₂ hr₁ hL hkc hkm
    (fun w ↦ (hℓ w).le) (ht y) (fun _ ↦ le_rfl) hs hx
  have hw : max β (1 - β) * log S.L ≤ 1 / 3 * r * S.toContSeq.RM := by
    have h₁ : max β (1 - β) ≤ 1 := max_le hβ.2.le (sub_le_self _ hβ.1.le)
    have h₀ := log_nonneg hL
    exact (mul_le_mul_of_nonneg_right h₁ h₀).trans (by
      change _ ≤ 2 / 3 * r * _ at hlog
      linarith only [hlog, mul_nonneg hβ.1.le h₀])
  refine hbound.trans ((hd.sum_mul_defect_le .general hL hβ.1.le hβ.2.le
    (eta_pos S.Lpos) s.formSpacing_eq hkc hkm hr hw (hsum y) z).trans_eq ?_)
  rw [show 1 / 3 * r = formGalerkinRate δ₀ / 3 by unfold r; ring]
  unfold formGalerkinConst c r
  ring

/-- Supplement `prop:form-galerkin` in block-test form. Inputs range over all
determining blocks of B, even on its extra shell. -/
def HasFormGalerkinBound (s : S.IsLocalShift) (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 s.fine)) (D : Set (Site (SequenceAverages.N0 s.fine)))
    (β r C : ℝ) : Prop :=
  HasBlockKernelBound (fun y : BD S s.dir ↦ ↑(Blk S.toDomSeq (S.toDomSeq.sc y) y))
    s.fineSites (s.formGalerkinError hG U D)
    (fun y w ↦ C * (S.L : ℝ) ^ (-β * S.toDomSeq.sc y) * sp S.L S.k (S.toDomSeq.sc y) ^ 2 *
      exp (-(r / 3 * S.toContSeq.dd (S.ef y) (s.fine.ef w))))

/-- **Supplement `prop:form-galerkin` from the defect sources.** The weighted
leg runs at `δ₀/81` and the lifted leg at `δ₀/2`. Use the general-shell exponent
of [WL] `lem:shell-reduction` at the lesser rate. -/
theorem formGalerkin_of_formDefect {β δ₀ K : ℝ} {u R}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ₀ ∈ Set.Ioc (0 : ℝ) 1) (hK : 0 < K)
    (hW : summationR1 S.L (1 / 3) (formGalerkinRate δ₀) ≤ S.toContSeq.RM)
    (hlog : (2 + β) * log S.L ≤ 2 / 3 * formGalerkinRate δ₀ * S.toContSeq.RM)
    (h : s.HasFormGalerkinEstimates hG U D δ₀ K u R)
    (hdef : s.HasCompressedFormSources hG U D β δ₀ K u R) :
    HasFormGalerkinBound s hG U D β (formGalerkinRate δ₀)
      (formGalerkinConst S.L β (formGalerkinRate δ₀) K) := by
  intro y z x hx g hg M hM hgM
  obtain ⟨w, hw, hm, hℓ⟩ := s.exists_fine_center y
  have hx' : x ∈ s.sharedSites w := ⟨y, y.2, hw.symm, hx⟩
  have hnorm : ‖g‖ ≤ M := by
    refine (pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ ?_
    by_cases hi : i ∈ s.fineSites z
    · exact hgM i hi
    · rw [Function.notMem_support.mp (mt (@hg i) hi), norm_zero]
      exact hM
  obtain ⟨f, he, hf⟩ := s.formGalerkinError_eq hG U D h hdef g
  let A := GsD S hG (fun _ ↦ True) (fun W ↦ LogM W.val)
    (firstAverage (fun _ ↦ True) (fun W ↦ LogM W.val) U) 1 s.dir (aC_ne S)
  let T := LinearMap.pi fun x ↦ LinearMap.pi fun μ ↦
    LinearMap.proj x ∘ₗ LinearMap.proj μ ∘ₗ A ∘ₗ s.firstLiftT U ∘ₗ R
  have hb := norm_liftedSource_le (T := T) hβ hδ hK (norm_nonneg g) hW hlog h.lift_bound
    (h.local_bound z g hg) hf hx'
  rw [hm, hℓ, formDist, hw, Int.cast_natCast] at hb
  rw [he]
  refine hb.trans (mul_le_mul_of_nonneg_left hnorm ?_)
  unfold formGalerkinConst
  have hc := summationC1_nonneg S.L (1 / 3) (formGalerkinRate δ₀)
  positivity

/-- The local cubes of Supplement `def:two-local-sequences` under
`eq:data-operator-conditions`, with width `L ^ e`. We allow any common centre.
The index supplied to `P` is the enlargement of Core `def:walk-cubes`(ii).
The thresholds `m₀`, `e₀`, `d₀` and the bound `10 * L ^ S.mM < L ^ S.mT` encode the size
conditions of Core `thm:walks`, and both runs require smallness on the cube enlarged
by `b + 9` layers. -/
def OnLocalCubes (G : GaugeGroup N) (L m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ)
    (P : ∀ {T : SeqDom} (_ : ℕ) (t : T.IsLocalShift), Config N (SequenceAverages.N0 t.fine) →
      Set (Site (SequenceAverages.N0 t.fine)) → Prop) : Prop :=
  ∀ (S : SeqDom), S.L = L → ∀ (s : S.IsLocalShift) (e m b : ℕ)
    (hme : m + 1 ≤ e) (heM : e + 1 ≤ S.mM) (j : ℕ) (hj : j ≤ S.k) (hj₀ : 0 < j)
    (c : Tor (ellT S.L S.mT)) (U : Config N (SequenceAverages.N0 s.fine)),
    m₀ ≤ m → e₀ ≤ e → d₀ ≤ S.mM → 10 * L ^ S.mM < L ^ S.mT →
    max (L : ℝ) (summationR1 L (1 / 3) (δ₀ / 81)) ≤ (L : ℝ) ^ e →
    2 ^ 10 * log L ≤ δ₀ * (L : ℝ) ^ e →
    SmallOn G s.fine (j + 1) (tcube s.fine (j + 1) c (b + 9)) U α 0 →
    SmallOn G S j (tcube S j c (b + 9))
      (firstAverage (fun _ ↦ True) (fun W ↦ LogM W.val) U) α 0 →
    P b (s.cubeShift b hme heM hj c hj₀) U
      (s.fine.ef ⁻¹' (cubeSpec s.fine e m b hme heM (j + 1) (Nat.succ_le_succ hj) c).tgt 0)

/-- The cubes for Supplement `prop:form-galerkin` with the enlargements of
Core `def:walk-cubes`(ii). Smallness is tested through nine further layers. -/
def OnGalerkinCubes (G : GaugeGroup N) (L m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ)
    (P : ∀ {T : SeqDom} (t : T.IsLocalShift), Config N (SequenceAverages.N0 t.fine) →
      Set (Site (SequenceAverages.N0 t.fine)) → Prop) : Prop :=
  OnLocalCubes G L m₀ e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 → P t U D

omit [NeZero N] in
/-- A uniform assertion on the cubes of Supplement `def:two-local-sequences`
persists under larger size thresholds and smaller field bounds. -/
theorem OnLocalCubes.mono {L m e d m' e' d' : ℕ} {α α' δ : ℝ} {P}
    (h : OnLocalCubes G L m e d α δ P)
    (hm : m ≤ m') (he : e ≤ e') (hd : d ≤ d') (hα : α' ≤ α) :
    OnLocalCubes G L m' e' d' α' δ P := by
  intro S hSL s e₁ m₁ b hme heM j hj hj₀ c U hm₁ he₁ hd₁ ht hw hl hu hv
  exact h S hSL s e₁ m₁ b hme heM j hj hj₀ c U (hm.trans hm₁) (he.trans he₁)
    (hd.trans hd₁) ht hw hl (hu.le_params hα le_rfl) (hv.le_params hα le_rfl)

omit [NeZero N] in
/-- A uniform assertion on the cubes of Supplement `def:two-local-sequences` implies each of its
consequences on the same cubes. -/
theorem OnLocalCubes.imp {L m e d : ℕ} {α δ : ℝ} {P Q} (h : OnLocalCubes G L m e d α δ P)
    (hPQ : ∀ {T : SeqDom} (b : ℕ) (t : T.IsLocalShift)
      (U : Config N (SequenceAverages.N0 t.fine)) (D : Set (Site (SequenceAverages.N0 t.fine))),
      P b t U D → Q b t U D) :
    OnLocalCubes G L m e d α δ Q := by
  intro S hSL s e₁ m₁ b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv
  exact hPQ _ _ _ _ (h S hSL s e₁ m₁ b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv)

omit [NeZero N] in
/-- Two uniform assertions on the cubes of Supplement `def:two-local-sequences` hold together under
the larger size thresholds and the smaller field bound. -/
theorem OnLocalCubes.and {L m e d m' e' d' : ℕ} {α α' δ : ℝ} {P Q}
    (h : OnLocalCubes G L m e d α δ P) (h' : OnLocalCubes G L m' e' d' α' δ Q) :
    OnLocalCubes G L (max m m') (max e e') (max d d') (min α α') δ
      fun b t U D ↦ P b t U D ∧ Q b t U D := by
  intro S hSL s e₁ m₁ b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv
  exact ⟨h.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (min_le_left _ _)
      S hSL s e₁ m₁ b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv,
    h'.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (min_le_right _ _)
      S hSL s e₁ m₁ b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv⟩

end WilsonLoop

end CoreLean
