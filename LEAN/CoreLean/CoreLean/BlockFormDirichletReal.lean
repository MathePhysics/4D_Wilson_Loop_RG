import CoreLean.BlockFormDirichletLattice
import CoreLean.SFTUReal

/-! Reality of the Dirichlet block-form source follows from reality of the average on
the compressed real fields. The transpose may be formed on the ambient complex space,
since the compressed inverse only uses the compression of that source. -/

namespace CoreLean
namespace BlockFormDirichlet

open Lattices SequenceIndex SequenceAverages SequenceOperators ConcretePairing SFBounds
  CompressedInverse PairConcrete SequenceSymmetry CriticalSequence

variable (S : SeqDom) {N : ℕ} [NeZero N] {G : GaugeGroup N}
variable (hG : G.LieInput) (d : Data S N)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F₁" => Form1 N (SequenceAverages.N0 S)
local notation "P" => piF1 hG d.ΩD
local notation "B" => pairForm1 (aC S)
local notation "Q" => Qseq S d.inN d.log d.U
local notation "Qstar" => QseqStar S d.inN d.log d.U
local notation "Gd" => GsD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)
local notation "Δ" => DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)

omit [NeZero N] in
private theorem wpair_real {ι : Type*} [Fintype ι] (r : ι → ℝ) (u v : ι → Mat)
    (hu : ∀ i, (u i).conjTranspose = u i) (hv : ∀ i, (v i).conjTranspose = v i) :
    (wpair (fun i => (r i : ℂ)) u v).im = 0 := by
  simp only [wpair_apply, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    fun i => ntr_herm_im (hu i) (hv i), mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

omit [NeZero N] in
private theorem pair_real (u v : F₁) (hu : ∀ i z, u i z ∈ G.lie) (hv : ∀ i z, v i z ∈ G.lie) :
    (B u v).im = 0 := by
  rw [pairForm1_apply', Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp only [aC, ← Complex.ofReal_pow]
  exact wpair_real _ _ _ (fun z => (hu i z).1) (fun z => (hv i z).1)

omit [NeZero N] in
private theorem pair_self_zero (v : F₁) (hv : ∀ i z, v i z ∈ G.lie)
    (hz : (B v v).re = 0) : v = 0 := by
  have hweight : 0 < (SequenceAverages.a0 S) ^ 4 := by
    exact pow_pos (SequenceAverages.a0_pos S) 4
  rw [pairForm1_apply', Complex.re_sum] at hz
  simp only [wpair_apply, Complex.re_sum, aC, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    show ∀ (i : Fin 4) z, (ntr (v i z * v i z)).re = hs2 (v i z) from
      fun i z => by rw [hs2, (hv i z).1]] at hz
  have hterm i z : 0 ≤ (SequenceAverages.a0 S) ^ 4 * hs2 (v i z) :=
    mul_nonneg hweight.le (hs2_nonneg _)
  funext i z
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Finset.sum_nonneg fun y _ => hterm j y)).mp hz i (Finset.mem_univ i)
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hterm i y)).mp hi z (Finset.mem_univ z)
  have hzero : hs2 (v i z) = 0 := (mul_eq_zero.mp hz').resolve_left hweight.ne'
  have hflat : flat (v i z) = 0 := norm_eq_zero.mp (by simp [norm_flat, hs, hzero])
  change v i z = 0
  exact flat.injective (by simpa only [map_zero] using hflat)

omit [NeZero N] in
private theorem projection_real (v : F₁) (hv : ∀ i z, v i z ∈ G.lie) :
    ∀ i z, P v i z ∈ G.lie := by
  intro i z
  by_cases hz : z ∈ bondsOf d.ΩD i
  · simpa [piF1, Set.indicator_apply, hz, RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hv i z))]
      using hv i z
  · simpa [piF1, Set.indicator_apply, hz] using G.zero_mem_lie

omit [NeZero N] in
/-- Both real components of a retained complex form can be chosen in
the same retained domain. -/
theorem fixed_real_decomposition (w : F₁) (hw : P w = w) :
    ∃ u v : F₁, P u = u ∧ P v = v ∧ (∀ i z, u i z ∈ G.lie) ∧ (∀ i z, v i z ∈ G.lie) ∧
      w = u + Complex.I • v := by
  have hwC i z : w i z ∈ G.lieC := by
    rw [← hw]
    by_cases hz : z ∈ bondsOf d.ΩD i
    · simpa [piF1, Set.indicator_apply, hz] using proj_mem hG (w i z)
    · simpa [piF1, Set.indicator_apply, hz] using GaugeGroup.lie_subset_lieC G.zero_mem_lie
  choose u hu v hv he using hwC
  have hs : w = u + Complex.I • v := funext fun i => funext fun z => he i z
  refine ⟨P u, P v, piF1_idem hG d.ΩD u, piF1_idem hG d.ΩD v,
    projection_real S hG d u hu, projection_real S hG d v hv, ?_⟩
  calc
    w = P w := hw.symm
    _ = P u + Complex.I • P v := by rw [hs, map_add, map_smul]

set_option maxHeartbeats 1600000 in
/-- The Dirichlet compression of the transposed average sends real layer data into
the real Lie algebra, provided the average does so on the supported real fields. -/
theorem compressed_transpose_mem_lie
    (hQ : ∀ v : F₁, P v = v → (∀ i z, v i z ∈ G.lie) → ∀ c, Q v c ∈ G.lie)
    (μ : LBond S → Mat) (hμ : ∀ c, μ c ∈ G.lie) :
    ∀ i z, P (Qstar μ) i z ∈ G.lie := by
  let w := P (Qstar μ)
  obtain ⟨u, v, _, hv, huR, hvR, hw⟩ :=
    fixed_real_decomposition S hG d w (piF1_idem hG d.ΩD _)
  have hsource : (B w v).im = 0 := by
    change (B (P (Qstar μ)) v).im = 0
    rw [piF1_symm, hv, QseqStar_spec]
    change (wpair (fun c : LBond S => ((c.ac ^ 4 : ℝ) : ℂ)) μ (Q v)).im = 0
    exact wpair_real _ _ _ (fun c => (hμ c).1) (fun c => (hQ v hv hvR c).1)
  have hparts : B w v = B u v + Complex.I * B v v := by
    rw [hw, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hparts] at hsource
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, pair_real S u v huR hvR] at hsource
  change ∀ i z, w i z ∈ G.lie
  rw [hw, pair_self_zero S v hvR hsource, smul_zero, add_zero]
  exact huR

set_option maxHeartbeats 2400000 in
-- The inverse and pairings share the dependent Dirichlet compression.
/-- A real compressed energy form gives a real compressed inverse. -/
theorem GsD_mem_lie_of_pair_real (hKG : IsUnit (ckern P Δ))
    (hA : ∀ u v : F₁, P u = u → P v = v →
      (∀ i z, u i z ∈ G.lie) → (∀ i z, v i z ∈ G.lie) → (B u (Δ v)).im = 0)
    (f : F₁) (hf : P f = f) (hfR : ∀ i z, f i z ∈ G.lie) :
    ∀ i z, Gd f i z ∈ G.lie := by
  let g := Gd f
  have hgP : P g = g := P_cinv (piF1_idem hG d.ΩD) f
  have hgA : P (Δ g) = f := (P_T_cinv (piF1_idem hG d.ΩD) hKG f).trans hf
  obtain ⟨u, v, hu, hv, huR, hvR, hg⟩ := fixed_real_decomposition S hG d g hgP
  have hvA (w : F₁) (hw : P w = w) (hwR : ∀ i z, w i z ∈ G.lie) : B w (Δ v) = 0 := by
    have hp : B w (Δ g) = B w f := by
      calc
        _ = B (P w) (Δ g) := by rw [hw]
        _ = B w (P (Δ g)) := piF1_symm hG d.ΩD _ _ _
        _ = _ := by rw [hgA]
    have him : (B w (Δ g)).im = 0 := by rw [hp]; exact pair_real S w f hwR hfR
    rw [hg, map_add, map_smul, map_add, map_smul, smul_eq_mul, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      hA w u hw hu hwR huR, zero_add] at him
    exact Complex.ext (by simpa using him) (by simpa using hA w v hw hv hwR hvR)
  let w := P (Δ v)
  obtain ⟨p, q, hp, hq, hpR, hqR, hw⟩ :=
    fixed_real_decomposition S hG d w (piF1_idem hG d.ΩD _)
  have hz (l : F₁) (hl : P l = l) (hlR : ∀ i z, l i z ∈ G.lie) : B w l = 0 := by
    change B (P (Δ v)) l = 0
    rw [piF1_symm hG d.ΩD, hl, pairForm1_symm]
    exact hvA l hl hlR
  have hpr := congrArg Complex.re (hz p hp hpR)
  rw [hw, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    pair_real S q p hqR hpR, sub_zero, add_zero, Complex.zero_re] at hpr
  have hp0 := pair_self_zero S p hpR hpr
  have hqr := congrArg Complex.im (hz q hq hqR)
  rw [hw, hp0, zero_add, map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.zero_im] at hqr
  have hq0 := pair_self_zero S q hqR hqr
  have hw0 : w = 0 := by rw [hw, hp0, hq0, smul_zero, add_zero]
  have hv0 : v = 0 := by
    have hleft := cinv_T_P (T := Δ) (piF1_idem hG d.ΩD) hKG v
    rw [hv, ← cinv_P (T := Δ) (piF1_idem hG d.ΩD) (Δ v)] at hleft
    change cinv P Δ w = v at hleft
    rw [hw0, map_zero] at hleft
    exact hleft.symm
  change ∀ i z, g i z ∈ G.lie
  rw [hg, hv0, smul_zero, add_zero]
  exact huR

/-- Reality of the solution in the block-form estimate follows by applying the
real-preservation part of the Dirichlet propagator theorem to the compressed source. -/
theorem block_solution_mem_lie
    (hQ : ∀ v : F₁, P v = v → (∀ i z, v i z ∈ G.lie) → ∀ c, Q v c ∈ G.lie)
    (hGd : ∀ v : F₁, P v = v → (∀ i z, v i z ∈ G.lie) → ∀ i z, Gd v i z ∈ G.lie)
    (μ : LBond S → Mat) (hμ : ∀ c, μ c ∈ G.lie) :
    ∀ i z, Gd (Qstar μ) i z ∈ G.lie := by
  have he : Gd (P (Qstar μ)) = Gd (Qstar μ) := cinv_P (piF1_idem hG d.ΩD) _
  rw [← he]
  exact hGd _ (piF1_idem hG d.ΩD _) (compressed_transpose_mem_lie S hG d hQ μ hμ)

end BlockFormDirichlet
end CoreLean

