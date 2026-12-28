module

public import CoreLean.PolarisationKernel
public import CoreLean.PolarisationProp
public import CoreLean.WilsonLoop.Core.Polarisation
public import CoreLean.WilsonLoop.Core.PolarisationHolomorphic
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Trace
public import CoreLean.WilsonLoop.GaugeGroup.AdSchur
public import CoreLean.WilsonLoop.GaugeGroup.ComplexSimple
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexification
public import CoreLean.WilsonLoop.Lattice.ConfigCastGroup

/-!
# Upstream's polarisation of regular terms, read on the fields of a torus

Upstream proves Core `prop:polarisation` (`RetainedSmallField.prop_polarisation`) for a family of
regular terms `𝐄` (`RegularTerms`) on its torus `SeqDom`, with a pair setting `PairSetting` and a
chart `ZoneChart` of `thm:background-field`(iii) at the trivial pair: the coefficients `Π(b, b')` of
the polarisation `polForm` of `Φ(B) = Σ_z 𝐄(U_j(e^{iB}), z)` (`polPhi`) decay, are symmetric,
vanish on the gradients, and have the moments `eq:polarisation-moments`.  Its fields are complex
(`𝔤^c`-valued) functions on the layer bonds `LBond` of the minimal sequence of `𝕋`, and its
coefficients are those of the trace form `Tr XY`.  Our functions are real functions of the real
(`𝔤`-valued) fields on the positive bonds `Fin 4 × Site n` of `T^{(j)}`, and our kernels
(`polarisationKernel`) are those of the scalar product `⟨X, Y⟩ = Re tr XY` (normalised trace).
This file is the dictionary between the two.

## Main definitions

* `zoneBondEquiv`, `levelBondEquiv`: the positive bonds `(μ, y)` of `T^{(j)}` are the layer bonds
  `zoneBond y μ` of the minimal sequence of `𝕋` of the order `j` (upstream's
  `zoneBond_bijective`).
* `zoneField`: a real field on our bonds as a field of upstream's layer bonds.
* `RegularTermsPresentation`: a real function `f` of the fields of `T^{(j)}` which is, near `0`
  and up to a constant, upstream's `Φ` of a family of regular terms, in a setting of
  `prop_polarisation`.

## Main statements

* `GaugeGroup.IsSimple.simpleLie`: our simplicity of `𝔤` gives upstream's `SimpleLie`.
* `RetainedSmallField.RegularTerms.contDiffAt_polPhi`: `Φ` is holomorphic at `0` for a family of
  regular terms in a setting of `prop_polarisation` (upstream's `polarisation_ward_data`);
  `RegularTermsPresentation.contDiffAt_polPhi`: for a presentation.
* `RegularTermsPresentation.ofReal_polarisation`: `Π_f(B₁, B₂) = Π(ι B₁, ι B₂)`, upstream's
  `polForm`.
* `RegularTermsPresentation.polarisationKernel_eq`: our kernel is `N Re Π_{μν}(x)`, `N` times the
  real part of upstream's kernel `polK`.

## Implementation notes

* The real structure of `𝔤^c` is the restriction of its complex structure; the norms are the
  operator norms of `Matrix.Norms.L2Operator`, as in upstream's files.
* The numbers of sites per side of upstream's level `j` (`nn (hS S) S.mT S.k j`) and of ours are
  identified by an equation carried by `RegularTermsPresentation`, and the sites by `Site.cast`
  (`Lattice/ConfigCast.lean`, `Lattice/ConfigCastGroup.lean`).

## References

* Core `def:polarisation`, `prop:polarisation`, `def:regular-terms`.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField

variable {N : ℕ} {G : GaugeGroup N}

/-! ### Simplicity -/

/-- **Our simplicity of `𝔤` is upstream's `SimpleLie`**: `𝔤^c` is `Ad`-irreducible
(`IsSimple.adIrreducible_lieCSubmodule`), and two elements of `𝔤 ⊆ 𝔤^c` do not commute. -/
theorem GaugeGroup.IsSimple.simpleLie [NeZero N] (hsimple : G.IsSimple) (hG : G.LieInput) :
    SimpleLie hG := by
  obtain ⟨A, hA, B, hB, hAB⟩ := hsimple.1
  exact ⟨hsimple.adIrreducible_lieCSubmodule hG, A, GaugeGroup.lie_subset_lieC hA, B,
    GaugeGroup.lie_subset_lieC hB, hAB⟩

/-! ### The trace form -/

namespace GaugeGroup.LieSpace

variable {hG : G.LieInput}

/-- **The trace form on `𝔤`**: `Tr XY = N ⟨X, Y⟩` with the unnormalised trace, a real number. -/
theorem trace_val_mul_val [NeZero N] (X Y : LieSpace hG) :
    Matrix.trace (val X * val Y) = ((N * inner ℝ X Y : ℝ) : ℂ) := by
  refine Complex.ext ?_ ?_
  · have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    rw [Complex.ofReal_re, inner_eq_re_ntr, ntr, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, mul_inv_cancel_left₀ hN]
  · rw [Complex.ofReal_im, (isHermitian_val X).im_trace_mul (isHermitian_val Y)]

end GaugeGroup.LieSpace

namespace WilsonLoop

/-! ### The bonds and the fields -/

variable [NeZero N] (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **The positive bonds `(μ, y)` of `T^{(j)}` are the layer bonds of the minimal sequence of `𝕋`
of the order `j`**: `(μ, y) ↦ zoneBond y μ = ⟨y, y + a_j e_μ⟩` (upstream's `zoneBond_bijective`). -/
def zoneBondEquiv : Fin 4 × Site (nn (hS S) S.mT S.k j) ≃ LBond (zoneT S Q univ j hj) :=
  (Equiv.prodComm _ _).trans (Equiv.ofBijective _ (zoneBond_bijective S Q hj))

@[simp]
theorem zoneBondEquiv_apply (b : Fin 4 × Site (nn (hS S) S.mT S.k j)) :
    zoneBondEquiv S Q hj b = zoneBond S Q hj b.2 b.1 :=
  rfl

variable {c : ℕ} (h : nn (hS S) S.mT S.k j = c)

/-- **The positive bonds of a torus with `c` sites per side** as the layer bonds of the level `j`
of upstream's torus, when that level has `c` sites per side. -/
def levelBondEquiv : Fin 4 × Site c ≃ LBond (zoneT S Q univ j hj) :=
  (Site.bondCastEquiv h.symm).trans (zoneBondEquiv S Q hj)

@[simp]
theorem levelBondEquiv_apply (b : Fin 4 × Site c) :
    levelBondEquiv S Q hj h b = zoneBond S Q hj (b.2.cast h.symm) b.1 :=
  rfl

theorem levelBondEquiv_symm_zoneBond (y : Site (nn (hS S) S.mT S.k j)) (μ : Fin 4) :
    (levelBondEquiv S Q hj h).symm (zoneBond S Q hj y μ) = (μ, y.cast h) := by
  rw [Equiv.symm_apply_eq, levelBondEquiv_apply, Site.cast_cast_symm]

/-- **A real field of the bonds of `T^{(j)}` as a field of upstream's layer bonds**: `B` with values
in `𝔤` is read at `zoneBond y μ` as `B(μ, y) ∈ 𝔤 ⊆ 𝔤^c`. -/
def zoneField :
    (Fin 4 × Site c → GaugeGroup.LieSpace hG) →L[ℝ]
      (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :=
  ContinuousLinearMap.pi fun b ↦
    (GaugeGroup.LieSpace.toLieC hG).comp
      (ContinuousLinearMap.proj ((levelBondEquiv S Q hj h).symm b))

@[simp]
theorem zoneField_apply (B : Fin 4 × Site c → GaugeGroup.LieSpace hG)
    (b : LBond (zoneT S Q univ j hj)) :
    zoneField S Q hj h B b = GaugeGroup.LieSpace.toLieC hG (B ((levelBondEquiv S Q hj h).symm b)) :=
  rfl

theorem zoneField_zoneBond (B : Fin 4 × Site c → GaugeGroup.LieSpace hG)
    (y : Site (nn (hS S) S.mT S.k j)) (μ : Fin 4) :
    zoneField S Q hj h B (zoneBond S Q hj y μ) =
      GaugeGroup.LieSpace.toLieC hG (B (μ, y.cast h)) := by
  rw [zoneField_apply, levelBondEquiv_symm_zoneBond]

open Classical in
/-- The field of a single bond is the field of the corresponding layer bond. -/
theorem zoneField_single (b : Fin 4 × Site c) (X : GaugeGroup.LieSpace hG) :
    zoneField S Q hj h (Pi.single b X) =
      Pi.single (levelBondEquiv S Q hj h b) (GaugeGroup.LieSpace.toLieC hG X) := by
  ext b' : 1
  rw [zoneField_apply]
  by_cases hb : b' = levelBondEquiv S Q hj h b
  · subst hb
    rw [Equiv.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne, map_zero]
    exact fun h' ↦ hb (by rw [← h', Equiv.apply_symm_apply])

omit [NeZero N] in
/-- The trace-form sum `Σ_{b, b'} P(b, b') Tr B₁(b) B₂(b')` at the fields of single bonds is
`P(b₀, b₁) Tr XY`. -/
theorem sum_sum_mul_trace_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ)) (P : ι → ι → ℂ) (b₀ b₁ : ι) (X Y : V) :
    ∑ b, ∑ b', P b b' * Matrix.trace (((Pi.single b₀ X : ι → V) b : Matrix (Fin N) (Fin N) ℂ) *
      ((Pi.single b₁ Y : ι → V) b' : Matrix (Fin N) (Fin N) ℂ)) =
      P b₀ b₁ * Matrix.trace ((X : Matrix (Fin N) (Fin N) ℂ) * (Y : Matrix (Fin N) (Fin N) ℂ)) := by
  rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ Finset.sum_eq_zero fun b' _ ↦ by
      simp [Pi.single_eq_of_ne hb]) (by simp),
    Finset.sum_eq_single b₁ (fun b' _ hb' ↦ by simp [Pi.single_eq_of_ne hb']) (by simp)]
  simp

/-! ### Functions given by regular terms -/

variable (hG) in
/-- **A real function of the fields of `T^{(j)}` given by upstream's regular terms**: a function `f`
of the real fields on the positive bonds of a torus with `c` sites per side which is, near `0` and
up to a constant, the function `Φ(B) = Σ_z 𝐄(U_j(e^{iB}), z)` (`polPhi`) of a family of regular
terms at scale `j` with the constants `α₀`, `α₁`, `E₀`, `κ`, read on the fields of upstream's level
`j` (`zoneField`), in a setting of upstream's `prop_polarisation` with the numbers `P₀` and the
block size `M = L^{m₀}` (Core `prop:polarisation`, `def:regular-terms`, `def:polarisation`). -/
structure RegularTermsPresentation (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (m₀ : ℕ)
    (α₀ α₁ E₀ κ : ℝ) (j : ℕ) {c : ℕ} (f : (Fin 4 × Site c → GaugeGroup.LieSpace hG) → ℝ) where
  /-- The torus and its sequence of domains. -/
  S : SeqDom
  /-- The pair setting. -/
  Q : PairSetting hG S
  L_eq : S.L = R₀.L
  mM_eq : S.mM = m₀
  sameNumbers : Q.P.SameNumbers P₀
  ϱ_le : Q.P.ϱ ≤ Q.layer.ϱb
  blockSize_le : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM
  βd_le : Q.βd ≤ Q.P.βb
  one_le : 1 ≤ j
  le_k : j ≤ S.k
  /-- The level `j` of the torus has `c` sites per side. -/
  nn_eq : nn (hS S) S.mT S.k j = c
  /-- The chart of `thm:background-field`(iii) at the trivial pair. -/
  chart : ZoneChart S Q univ j le_k
  /-- The family of regular terms. -/
  terms : RegularTerms (S := S) Q j α₀ α₁ E₀ κ
  /-- The constant. -/
  const : ℂ
  /-- `f = Φ ∘ ι + const` near `0`. -/
  eventuallyEq : ∀ᶠ B in 𝓝 0,
    (f B : ℂ) = polPhi S chart terms.E (zoneField S Q le_k nn_eq B) + const

/-- **`Φ` is holomorphic at `0`** for a family of regular terms in a setting of `prop_polarisation`:
it is a finite sum of the terms of `prop:near-derivatives`, holomorphic at `0` (upstream's
`polarisation_ward_data`, for the family with the constants `min{α_i, a₆}`, `RegularTerms.mono`, and
`polPhi_eq_sum`). -/
theorem _root_.CoreLean.RetainedSmallField.RegularTerms.contDiffAt_polPhi
    {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ}
    {α₀ α₁ E₀ κ : ℝ} {hj : j ≤ S.k} (T : RegularTerms Q j α₀ α₁ E₀ κ) (c : ZoneChart S Q univ j hj)
    (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hP₀ : P₀.Good)
    (hL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) (hj1 : 1 ≤ j)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ContDiffAt ℂ 2 (polPhi S c T.E) 0 := by
  obtain ⟨a₆, c₂₀, ha₆, hc₂₀, hWD⟩ := polarisation_ward_data G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨hAn, -⟩ := hWD S Q hL hSame hϱ hM hβd hj1
    hj c (lt_min hα₀ ha₆) (lt_min hα₁ ha₆) (min_le_right _ _) (min_le_right _ _)
    (T.mono (min_le_left _ _) (min_le_left _ _)).toOldFamily
  have hpos : 0 < 2 * c₂₀ * min (min α₀ a₆) (min α₁ a₆) := by
    have := lt_min (lt_min hα₀ ha₆) (lt_min hα₁ ha₆)
    positivity
  rw [polPhi_eq_sum]
  refine AnalyticAt.contDiffAt (Finset.analyticAt_fun_sum _ fun y _ ↦
    Finset.analyticAt_fun_sum _ fun X hX ↦ ?_)
  exact hAn y X hX 0 (by rwa [norm_zero])

namespace RegularTermsPresentation

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {m₀ : ℕ} {α₀ α₁ E₀ κ : ℝ}
  {f : (Fin 4 × Site c → GaugeGroup.LieSpace hG) → ℝ}
  (r : RegularTermsPresentation hG R₀ P₀ m₀ α₀ α₁ E₀ κ j f)

/-- **`Φ` is holomorphic at `0`** for the family of the presentation
(`RegularTerms.contDiffAt_polPhi`). -/
theorem contDiffAt_polPhi (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hP₀ : P₀.Good)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ContDiffAt ℂ 2 (polPhi r.S r.chart r.terms.E) 0 :=
  r.terms.contDiffAt_polPhi r.chart hGc hconn hP₀ r.L_eq r.sameNumbers r.ϱ_le r.blockSize_le
    r.βd_le r.one_le hα₀ hα₁

/-- **The polarisation of `f` is upstream's polarisation of the family** (Core
`def:polarisation`): `Π_f(B₁, B₂) = Π(ι B₁, ι B₂)` for the real fields `B₁`, `B₂`, with `ι` the
inclusion `zoneField` of the real fields into upstream's complex fields. -/
theorem ofReal_polarisation [NeZero c] (hΦ : ContDiffAt ℂ 2 (polPhi r.S r.chart r.terms.E) 0)
    (B₁ B₂ : Fin 4 × Site c → GaugeGroup.LieSpace hG) :
    (polarisation f B₁ B₂ : ℂ) = polForm r.S r.chart r.terms.E
      (zoneField r.S r.Q r.le_k r.nn_eq B₁) (zoneField r.S r.Q r.le_k r.nn_eq B₂) := by
  have h := ofReal_polarisation_eq_iteratedFDeriv (F := f) (Φ := polPhi r.S r.chart r.terms.E) (zoneField r.S r.Q r.le_k r.nn_eq) r.const hΦ
  have h2 := h (r.eventuallyEq.mono fun B hB => hB) B₁ B₂
  rw [h2, polForm]

/-- **Our kernel of `f` is `N` times the real part of upstream's kernel**: if the polarisation of
the family has the coefficients `P` (`def:polarisation`(ii), with the trace form `Tr XY`), then
`Π_{μν}(x) = N Re P(⟨0, e_μ⟩, ⟨x, x + e_ν⟩)` for our kernel (`polarisationKernel`, with the
scalar product `⟨X, Y⟩ = Re tr XY = N⁻¹ Tr XY`). -/
theorem polarisationKernel_eq [NeZero c] (hsimple : G.IsSimple)
    (hΦ : ContDiffAt ℂ 2 (polPhi r.S r.chart r.terms.E) 0)
    (P : LBond (zoneT r.S r.Q univ j r.le_k) → LBond (zoneT r.S r.Q univ j r.le_k) → ℂ)
    (hP : ∀ B₁ B₂ : LBond (zoneT r.S r.Q univ j r.le_k) → G.lieCSubmodule hG,
      polForm r.S r.chart r.terms.E B₁ B₂ =
        ∑ b, ∑ b', P b b' *
          Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)))
    (μ ν : Fin 4) (x : Site c) :
    polarisationKernel f μ ν x = N * (polK r.S r.Q r.le_k P μ ν (x.cast r.nn_eq.symm)).re := by
  classical
  have := GaugeGroup.IsSimple.nontrivial_lieSpace hsimple hG
  refine polarisationCoeff_eq_of_forall fun X Y ↦ ?_
  have h := r.ofReal_polarisation hΦ (Pi.single (μ, 0) X) (Pi.single (ν, x) Y)
  rw [hP, zoneField_single, zoneField_single, sum_sum_mul_trace_single,
    GaugeGroup.LieSpace.coe_toLieC, GaugeGroup.LieSpace.coe_toLieC,
    GaugeGroup.LieSpace.trace_val_mul_val] at h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_mul_ofReal] at hre
  rw [hre, polK, levelBondEquiv_apply, levelBondEquiv_apply, Site.cast_zero, smul_eq_mul]
  ring

/-- **The polarisation of `f` vanishes on the gradients** (Core `prop:polarisation`(iii)): if the
polarisation of the family has the coefficients `P` and `Σ_b P(b, b')(λ(b₊) - λ(b₋)) = 0` for the
complex functions `λ` on the sites, then `Π_f(dl, B) = 0` for the functions `l` on the sites of
`T^{(j)}` with values in `𝔤`: `Tr(dl(b) Y)` is the gradient of `λ_Y = Tr(l(·) Y)`. -/
theorem polarisation_bondGradient [NeZero c]
    (hΦ : ContDiffAt ℂ 2 (polPhi r.S r.chart r.terms.E) 0)
    (P : LBond (zoneT r.S r.Q univ j r.le_k) → LBond (zoneT r.S r.Q univ j r.le_k) → ℂ)
    (hP : ∀ B₁ B₂ : LBond (zoneT r.S r.Q univ j r.le_k) → G.lieCSubmodule hG,
      polForm r.S r.chart r.terms.E B₁ B₂ =
        ∑ b, ∑ b', P b b' *
          Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)))
    (hward : ∀ (lam : Site (SequenceAverages.N0 (zoneT r.S r.Q univ j r.le_k)) → ℂ)
      (b' : LBond (zoneT r.S r.Q univ j r.le_k)),
      ∑ b, P b b' * (lam (bondPlus _ b) - lam (bondMinus _ b)) = 0)
    (l : Site c → GaugeGroup.LieSpace hG) (B : Fin 4 × Site c → GaugeGroup.LieSpace hG) :
    polarisation f (bondGradient _ l) B = 0 := by
  -- `Tr(dl(b) Y) = λ_Y(b₊) - λ_Y(b₋)`
  let lam (Y : Matrix (Fin N) (Fin N) ℂ)
      (z : Site (SequenceAverages.N0 (zoneT r.S r.Q univ j r.le_k))) : ℂ :=
    Matrix.trace (GaugeGroup.LieSpace.val (l ((crd r.S j (r.S.ef z)).cast r.nn_eq)) * Y)
  have hgrad (Y : Matrix (Fin N) (Fin N) ℂ) (b : LBond (zoneT r.S r.Q univ j r.le_k)) :
      Matrix.trace (((zoneField r.S r.Q r.le_k r.nn_eq (bondGradient _ l) b :
        G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) * Y) =
        lam Y (bondPlus _ b) - lam Y (bondMinus _ b) := by
    obtain ⟨⟨κ, y⟩, rfl⟩ := (zoneBondEquiv r.S r.Q r.le_k).surjective b
    rw [zoneBondEquiv_apply, zoneField_zoneBond]
    simp only [lam, crd_bondPlus, crd_bondMinus, bondGradient_apply, map_sub,
      Submodule.coe_sub, GaugeGroup.LieSpace.coe_toLieC, sub_mul, Matrix.trace_sub,
      Site.cast_add, unit, Site.cast_single]
  have h := r.ofReal_polarisation hΦ (bondGradient _ l) B
  rw [hP, Finset.sum_comm] at h
  simp_rw [hgrad] at h
  rw [Finset.sum_eq_zero fun b' _ ↦ hward _ b'] at h
  exact_mod_cast h

end RegularTermsPresentation

end WilsonLoop

end CoreLean
