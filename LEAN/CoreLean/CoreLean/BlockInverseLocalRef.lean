module

public import CoreLean.BlockInverseSpacing
public import CoreLean.LocalInverseFinal

@[expose] public section

/-! # `lem:block-inverse-walks`, (P4f): the local inverse of the shifted block form at the reference pair

BALABAN_CORE.tex, l. 10333, with the shifted operator. On a set `s` of retained bonds let `F = 1_sF1_s` differ from an
operator `A` whose scaled entries are those of the chart's kernel `K` extended to all matrices and shifted,
`K̂ + γ_bP_{Wᗮ}` (`scaled_entry_shift`), by an error whose scaled entries are at most `ε₀e^{-δ'd}` in the operator norm of
the matrices. Write `K̂ + γ_bP_{Wᗮ} = 𝒯₀ + 𝒯₁` with `𝒯₀ = K̂₀ + γ_bP_{Wᗮ}` (the real reference: decay `κ + γ_b` at the rate
`δ₀/8`, `decay_embK`; coercive with `γ_b`, `coercive_embK` after `retainedKernel_coercive`) and `𝒯₁ = (K − K₀)^` (the
conjugated norms at most `C_Tα₁ ≤ γ_b/8` for the rates up to `δ₀/16`, `opBound_embK`). The row sums over the retained
bonds are `4c₁(½, r/2)` at the rate `r/4` (`retainedKernel_sum_layer_first_end`, `retainedKernel_sum_centers_half`).
`lem:local-inverse`(ii) (`local_inverse_ii`) inverts the scaled kernel of `F` with the rate
`θ = min{θ₀, δ₀/16, γ_bδ₀/(192(κ + γ_b)c₁(½, δ₀/16))}`, the error entering through its scaled kernel with the norm
`√Nε₀e^{-δ'd}` (`norm_scKer_le`), and `scaled_inverse` gives the inverse of `F` on the functions on `s` with the entries
`≤ √N a_c^{-3}a_{c'}(2/γ_b)e^{-θd}` (`shifted_local_inverse`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal BlockFormDirichlet KernelEmbed
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

lemma entry_add_arg (A : Dat) (c c' : LBond S) (Z Z' : Mat) :
    entry A c c' (Z + Z') = entry A c c' Z + entry A c c' Z' := by
  unfold entry
  rw [Pi.single_add, map_add, Pi.add_apply]

variable {ΩD : Set (Tor (ellT S.L S.mT))}

/-- **The scaled kernel** of an operator on the data on a set `s` of retained bonds:
`flat Z ↦ flat(a_c a_{c'}^{-3}𝒜[c, c']Z)`. -/
def scKer (s : Finset (retainedLayerBonds S ΩD)) (A : Dat) : s → s → (EN →L[ℂ] EN) :=
  fun k k' => LinearMap.toContinuousLinearMap
    { toFun := fun v => flat ((((k.1.1.ac * (k'.1.1.ac ^ 3)⁻¹ : ℝ)) : ℂ) • entry A k.1.1 k'.1.1 (flat.symm v))
      map_add' := fun v w => by rw [map_add, entry_add_arg, smul_add, map_add]
      map_smul' := fun a v => by
        rw [RingHom.id_apply, LinearEquiv.map_smul flat.symm a v, entry_smul, smul_comm _ a,
          LinearEquiv.map_smul] }

lemma scKer_apply (s : Finset (retainedLayerBonds S ΩD)) (A : Dat) (k k' : s) (Z : Mat) :
    scKer s A k k' (flat Z) = flat ((((k.1.1.ac * (k'.1.1.ac ^ 3)⁻¹ : ℝ)) : ℂ) • entry A k.1.1 k'.1.1 Z) := by
  simp only [scKer, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.symm_apply_apply]

/-- **The norm of a scaled kernel entry** is at most `√N` times the operator-norm bound of the scaled matrix entry. -/
lemma norm_scKer_le (s : Finset (retainedLayerBonds S ΩD)) (A : Dat) (k k' : s) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ Z : Mat, ‖(((k.1.1.ac * (k'.1.1.ac ^ 3)⁻¹ : ℝ)) : ℂ) • entry A k.1.1 k'.1.1 Z‖ ≤ b * ‖Z‖) :
    ‖scKer s A k k'‖ ≤ Real.sqrt N * b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hb) fun v => ?_
  set Z := flat.symm v with hZ
  have hv : v = flat Z := by rw [hZ, LinearEquiv.apply_symm_apply]
  have hZv : ‖Z‖ ≤ ‖v‖ := by
    have h1 := opNorm_le_sqrt_mul_hs Z
    rwa [← norm_flat, ← hv] at h1
  rw [hv, scKer_apply, norm_flat, ← hv]
  calc Real.sqrt N * hs ((((k.1.1.ac * (k'.1.1.ac ^ 3)⁻¹ : ℝ)) : ℂ) • entry A k.1.1 k'.1.1 Z)
      ≤ Real.sqrt N * (b * ‖Z‖) :=
        mul_le_mul_of_nonneg_left ((hs_le_opNorm (NeZero.pos N) _).trans (h Z)) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt N * (b * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZv hb) (Real.sqrt_nonneg _)
    _ = Real.sqrt N * b * ‖v‖ := by ring

lemma OpBound.mono' {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {K : ι → ι → (V →L[ℂ] V)} {a b : ℝ} (hK : OpBound K a) (hab : a ≤ b) :
    OpBound K b := fun μ => (hK μ).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))

/-- **The row sums over the retained bonds**: `Σ_{c'}e^{-(r/4)d(c₋, c'₋)} ≤ 4c₁(½, r/2)`. -/
lemma retained_row_sum (hRM : S.L ≤ S.R * S.L ^ S.mM) {r : ℝ} (hr : 0 < r)
    (hrm : S.toContSeq.r1 (1 / 2) (r / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (c : retainedLayerBonds S ΩD) :
    ∑ c' : retainedLayerBonds S ΩD,
      Real.exp (-(r / 4) * dB S (layerInitialCenter c.val) (layerInitialCenter c'.val)) ≤
      4 * S.toContSeq.c1 (1 / 2) (r / 2) := by
  have h1 := retainedKernel_sum_layer_first_end (ΩD := ΩD) hRM
    (fun p => Real.exp (-(r / 4 * dB S (layerInitialCenter c.val) p))) (fun _ => (Real.exp_pos _).le)
  have h2 := retainedKernel_sum_centers_half hr hrm (layerInitialCenter c.val)
  calc ∑ c' : retainedLayerBonds S ΩD,
        Real.exp (-(r / 4) * dB S (layerInitialCenter c.val) (layerInitialCenter c'.val))
      = ∑ c' : retainedLayerBonds S ΩD,
        Real.exp (-(r / 4 * dB S (layerInitialCenter c.val) (layerInitialCenter c'.val))) :=
        Finset.sum_congr rfl fun c' _ => by rw [neg_mul]
    _ ≤ 8 * ∑ p : Bp S, Real.exp (-(r / 4 * dB S (layerInitialCenter c.val) p)) := h1
    _ ≤ 8 * (S.toContSeq.c1 (1 / 2) (r / 2) / 2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 4 * S.toContSeq.c1 (1 / 2) (r / 2) := by ring

/-- **The local inverse of the shifted block form at the reference pair** (P4f). -/
theorem shifted_local_inverse
    (K₀ K : retainedLayerBonds S ΩD → retainedLayerBonds S ΩD → (lieCE hG →L[ℂ] lieCE hG))
    {δ₀ κ γb CTα δ' θ₀ ε₀ : ℝ} (hδ₀ : 0 < δ₀) (hκ : 1 ≤ κ) (hγb : 0 < γb) (hδ' : 0 < δ')
    (hθ₀ : 0 < θ₀) (hθ₀' : θ₀ ≤ δ' / 2) (hθ₀16 : θ₀ ≤ δ₀ / 16) (hε₀ : 0 ≤ ε₀)
    (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hr1 : S.toContSeq.r1 (1 / 2) (δ₀ / 8 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr1' : S.toContSeq.r1 (1 / 2) δ' ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hdecay : ∀ c p : retainedLayerBonds S ΩD, ‖K₀ c p‖ ≤
      κ * Real.exp (-(δ₀ / 8 * dB S (layerInitialCenter c.val) (layerInitialCenter p.val))))
    (hreal : ∀ μ : L2 (retainedLayerBonds S ΩD) (lieCE hG), (∀ c, μ.ofLp c ∈ lieW hG) →
      ∀ c, (kerApply K₀ μ).ofLp c ∈ lieW hG)
    (hpos : ∀ μ : L2 (retainedLayerBonds S ΩD) (lieCE hG), (∀ c, μ.ofLp c ∈ lieW hG) →
      γb * (∑ c, hs2 (retainedKernelValue (μ.ofLp c))) ≤
        (∑ c, ntr (retainedKernelValue (μ.ofLp c) * retainedKernelValue ((kerApply K₀ μ).ofLp c))).re)
    (hpert : ∀ (y : Bp S) (r : ℝ), 0 ≤ r → r ≤ δ₀ / 16 →
      OpBound (V := lieCE hG) (conjKer (V := lieCE hG) r
        (fun c : retainedLayerBonds S ΩD => dB S (layerInitialCenter c.val) y) (K - K₀)) CTα)
    (hCT : CTα ≤ γb / 8)
    (s : Finset (retainedLayerBonds S ΩD)) (F A : Dat)
    (hFl : (restrBonds (sBonds s)).comp F = F) (hFr : F.comp (restrBonds (sBonds s)) = F)
    (hA : ∀ (k k' : s) (Z : Mat),
      (embK (lieCE hG) K + compK (lieCE hG) γb : retainedLayerBonds S ΩD → retainedLayerBonds S ΩD →
        (EN →L[ℂ] EN)) k.1 k'.1 (flat Z) =
        flat ((((k.1.1.ac * (k'.1.1.ac ^ 3)⁻¹ : ℝ)) : ℂ) • entry A k.1.1 k'.1.1 Z))
    (hE : ∀ (k k' : s) (Z : Mat),
      ‖(((k.1.1.ac * (k'.1.1.ac ^ 3)⁻¹ : ℝ)) : ℂ) • entry (A - F) k.1.1 k'.1.1 Z‖ ≤
        ε₀ * Real.exp (-(δ' * dB S (layerInitialCenter k.1.1) (layerInitialCenter k'.1.1))) * ‖Z‖)
    (hsmall : 4 * S.toContSeq.c1 (1 / 2) δ' * (Real.sqrt N * ε₀) ≤ γb / 8) :
    let θ := min θ₀ (min (δ₀ / 8 / 2)
      (γb * (δ₀ / 8) / (6 * (κ + γb) * (4 * S.toContSeq.c1 (1 / 2) (δ₀ / 8 / 2)))))
    ∃ Γ : Dat, F.comp Γ = restrBonds (sBonds s) ∧ Γ.comp F = restrBonds (sBonds s) ∧
      Γ.comp (restrBonds (sBonds s)) = Γ ∧ (restrBonds (sBonds s)).comp Γ = Γ ∧
      ∀ (k k' : s) (Z : Mat), ‖entry Γ k.1.1 k'.1.1 Z‖ ≤ Real.sqrt N * ((k.1.1.ac ^ 3)⁻¹ * k'.1.1.ac) *
        (2 / γb * Real.exp (-(θ * dB S (layerInitialCenter k.1.1) (layerInitialCenter k'.1.1)))) * ‖Z‖ := by
  intro θ
  letI : PseudoMetricSpace (Bp S) := bpMetric S
  let fe : retainedLayerBonds S ΩD → Bp S := fun c => layerInitialCenter c.val
  have hdist : ∀ c c' : retainedLayerBonds S ΩD,
      dist (fe c) (fe c') = dB S (layerInitialCenter c.val) (layerInitialCenter c'.val) := fun _ _ => rfl
  have hδ : 0 < δ₀ / 8 := by positivity
  -- the row sums
  have hK : ∀ c, ∑ c', Real.exp (-(δ₀ / 8 / 4) * dist (fe c) (fe c')) ≤
      4 * S.toContSeq.c1 (1 / 2) (δ₀ / 8 / 2) := fun c => retained_row_sum hRM hδ hr1 c
  have hK' : ∀ c, ∑ c', Real.exp (-(δ' / 2) * dist (fe c) (fe c')) ≤ 4 * S.toContSeq.c1 (1 / 2) δ' := by
    intro c
    have e2 : 2 * δ' / 2 = δ' := by ring
    have h := retained_row_sum hRM (r := 2 * δ') (by positivity) (by rw [e2]; exact hr1') c
    have e1 : 2 * δ' / 4 = δ' / 2 := by ring
    rw [e1, e2] at h
    exact h
  have hK0 : 0 < 4 * S.toContSeq.c1 (1 / 2) (δ₀ / 8 / 2) :=
    mul_pos (by norm_num) (c1_pos S (by norm_num) (by positivity))
  -- the reference kernel and its perturbation
  set T0 := embK (lieCE hG) K₀ + compK (lieCE hG) γb with hT0
  set T1 := embK (lieCE hG) (K - K₀) with hT1
  have ha : ∀ c c', ‖T0 c c'‖ ≤ (κ + γb) * Real.exp (-(δ₀ / 8) * dist (fe c) (fe c')) := by
    intro c c'
    rw [neg_mul]
    exact decay_embK (lieCE hG) (fun c c' => dist (fe c) (fe c')) (fun c => dist_self _) hγb.le
      (fun c c' => by rw [hdist]; exact hdecay c c') c c'
  have hcoer : ∀ μ : L2 (retainedLayerBonds S ΩD) EN, γb * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply T0 μ)) :=
    coercive_embK (lieCE hG) hγb.le le_rfl (retainedKernel_coercive hG K₀ hreal hpos)
  have hc : ∀ (y : Bp S) (r : ℝ), 0 ≤ r → r ≤ θ₀ → OpBound (conjKer r (fun c => dist (fe c) y) T1) (γb / 8) := by
    intro y r h0 h1
    rw [hT1, conjKer_embK]
    exact opBound_embK (lieCE hG) (by positivity) (OpBound.mono' (hpert y r h0 (h1.trans hθ₀16)) hCT)
  -- the error
  set E := scKer s (A - F) with hEdef
  have hE' : ∀ c c' : s, ‖E c c'‖ ≤ Real.sqrt N * ε₀ * Real.exp (-δ' * dist (fe c) (fe c')) := by
    intro c c'
    have h := norm_scKer_le s (A - F) c c' (b := ε₀ * Real.exp (-(δ' * dB S (layerInitialCenter c.1.1)
      (layerInitialCenter c'.1.1)))) (by positivity) (hE c c')
    rw [hdist, neg_mul, ← mul_assoc] at *
    exact h
  have hL := local_inverse_ii (κ := κ + γb) s fe hδ (by positivity) hγb hθ₀ hθ₀' hK0
    (mul_nonneg (Real.sqrt_nonneg _) hε₀) hK hK' hsmall T0 T1 ha hcoer hc E hE'
  -- the scaled kernel of `F`
  have hKf : ∀ (k k' : s) (Z : Mat), (compress s T0 + (compress s T1 - E)) k k' (flat Z) =
      flat ((((k.1.1.ac * (k'.1.1.ac ^ 3)⁻¹ : ℝ)) : ℂ) • entry F k.1.1 k'.1.1 Z) := by
    intro k k' Z
    have hsum : T0 k.1 k'.1 + T1 k.1 k'.1 =
        (embK (lieCE hG) K + compK (lieCE hG) γb : retainedLayerBonds S ΩD → retainedLayerBonds S ΩD →
          (EN →L[ℂ] EN)) k.1 k'.1 := by
      rw [hT0, hT1, embK_sub]
      simp only [Pi.add_apply, Pi.sub_apply]
      abel
    have e : (compress s T0 + (compress s T1 - E)) k k' = (T0 k.1 k'.1 + T1 k.1 k'.1) - E k k' := by
      simp only [compress, Pi.add_apply, Pi.sub_apply]
      abel
    rw [e, hsum, ContinuousLinearMap.sub_apply, hA, hEdef, scKer_apply, entry_sub, smul_sub, map_sub, sub_sub_cancel]
  obtain ⟨Γ, h1, h2, h3, h4, h5⟩ := scaled_inverse s F hFl hFr _ hKf hL.1
    (fun k k' => 2 / γb * Real.exp (-(θ * dB S (layerInitialCenter k.1.1) (layerInitialCenter k'.1.1))))
    (fun k k' => by positivity)
    (fun k k' u w hu => by
      have h := hL.2 k k' u w hu
      rw [← neg_mul]
      exact h)
  exact ⟨Γ, h1, h2, h3, h4, h5⟩

end WalkFamilies
end CoreLean

end
