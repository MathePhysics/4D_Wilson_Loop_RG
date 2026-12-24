module

public import CoreLean.GB4
public import CoreLean.SBW25

@[expose] public section

/-! # `lem:g-walks`: the block bound of `𝒵^P_□ = Z_□G'_□Q'^*χ` at a configuration with the frame data

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): "As for `𝒵_□` in the proof of
Lemma `scalar-block-inverse-walks`: `𝒵^P_□ ≔ Z_□G'_□Q'^*χ`, `(64e^{7δ}B_sf e^{-δM_w/(4L³)}, 0, δ/4)`". On single data
`Zδ_{y'}` at a point `y'` of `□`, `g = Q'^*χ(Zδ_{y'})` is supported in `Δ(y')` and bounded by `2‖Z‖`; `local_value` bounds
`G'_□g` at every site, and `Zq_val_far` bounds `Z_□G'_□g` on the blocks, with the factor `e^{-(ρ/2)(M/L³ − 2)}` from the
distance of the points where `Z_□` does not vanish to `□`. The values vanish on the blocks whose centres lie outside `□̃⁶`
(`Zq_vanish_far`).
* `gwZP`, `gwZP_apply`, `gwZP_single_sum`, `gwZP_single_zero`, `zPConst`, `gwZP_single`, `gwZP_HB_frame`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "a2" => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)

/-- **`𝒵^P_□ = ZG_qQ'^*χ`**, from data to sources. -/
def gwZP {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S)) : Op :=
  Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Qsd S U *
    hmulL (inC hM hR (q := q))

lemma gwZP_apply {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) :
    gwZP hme heM hD hq U f = Zq hM hR (inD_of_inDdir S hM hR hD hq) hme heM U
      (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (Qsd S U (hmulL (inC hM hR (q := q)) f))) := by
  have ha : a2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  unfold gwZP
  simp only [Module.End.mul_apply, Zop, Gqaop, LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ ha,
    one_smul]
  rfl

/-- **`𝒵^P_□ν = Σ_{y'}𝒵^P_□(ν(y')δ_{y'})`.** -/
lemma gwZP_single_sum {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) :
    gwZP hme heM hD hq U f = ∑ y' : Bp S, gwZP hme heM hD hq U (Pi.single y'.1 (f y'.1)) := by
  classical
  have hQ : Qsd S U (hmulL (inC hM hR (q := q)) f) =
      Qsd S U (hmulL (inC hM hR (q := q)) (∑ y' : Bp S, Pi.single y'.1 (f y'.1))) := by
    refine Qsd_congr_detB U fun z hz => ?_
    change ((inC hM hR (q := q) z : ℝ) : ℂ) • f z =
      ((inC hM hR (q := q) z : ℝ) : ℂ) • (∑ y' : Bp S, Pi.single y'.1 (f y'.1) : Fine → Mat) z
    have hs : (∑ y' : Bp S, Pi.single y'.1 (f y'.1) : Fine → Mat) z = f z := by
      rw [Finset.sum_apply, Finset.sum_eq_single ⟨z, hz⟩]
      · simp
      · intro y' _ hne
        have : z ≠ y'.1 := fun h => hne (Subtype.ext h.symm)
        simp [Pi.single_eq_of_ne this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs]
  have h : gwZP hme heM hD hq U f = gwZP hme heM hD hq U (∑ y' : Bp S, Pi.single y'.1 (f y'.1)) := by
    show (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U)
        (Qsd S U (hmulL (inC hM hR (q := q)) f)) =
      (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U)
        (Qsd S U (hmulL (inC hM hR (q := q)) (∑ y' : Bp S, Pi.single y'.1 (f y'.1))))
    rw [hQ]
  rw [h, map_sum]

open scoped Classical in
/-- **`𝒵^P_□(Zδ_{y'}) = 0` when `χ(y') = 0`.** -/
lemma gwZP_single_zero {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (y' : Fine) (Z : Mat) (h0 : inC hM hR (q := q) y' = 0) :
    gwZP hme heM hD hq U (Pi.single y' Z) = 0 := by
  have hz : hmulL (inC hM hR (q := q)) (Pi.single y' Z : Fine → Mat) = 0 := by
    funext z
    change ((inC hM hR (q := q) z : ℝ) : ℂ) • (Pi.single y' Z : Fine → Mat) z = 0
    by_cases hzy : z = y'
    · rw [hzy, h0]; simp
    · rw [Pi.single_eq_of_ne hzy, smul_zero]
  show (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U)
      (Qsd S U (hmulL (inC hM hR (q := q)) (Pi.single y' Z))) = 0
  rw [hz, map_zero, map_zero]

omit [NeZero N] in
/-- **The constant of the block bound of `𝒵^P_□`**: `32·(B_s e^{6ρ}·2)·e^{-(ρ/2)(M/L³ − 2)}`, `ρ = (7/8)δ`. -/
def zPConst (S : SeqDom) (Bs δ : ℝ) : ℝ :=
  32 * (Bs * Real.exp (6 * (7 / 8 * δ)) * 2) *
    Real.exp (-(7 / 8 * δ / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))

open scoped Classical in
/-- **`𝒵^P_□` on single data** at a configuration with the frame data: `‖𝒵^P_□(Zδ_{y'})‖_{y''} ≤
zPConst·e^{-(ρ/2)d(y'', y')}‖Z‖`. -/
theorem gwZP_single (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (V : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x (Z : Mat), ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq, ∀ x (Z : Mat),
      ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR1 : 1 ≤ S.R)
    (B : Fin 4 → Fine → Mat) (u : Fine → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B) α₁
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))) η
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ)
    (hGp : Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) =
      SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) u *
        Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
              (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B)))
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) *
        SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun x => (u x)⁻¹))
    (y' : Bp S) (Z : Mat) (y'' : Bp S) :
    nrmB S (gwZP hme heM hD hq V (Pi.single y'.1 Z)) y'' ≤
      zPConst S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4)) δ *
        (Real.exp (-(7 / 8 * δ / 2 * S.dF y''.1 y'.1)) * ‖Z‖) := by
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hTd
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hδ : 0 ≤ δ := H.hδ0.le
  have hBs : 0 ≤ Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := mul_nonneg (Real.sqrt_nonneg _) hcn.1
  have hRHS : 0 ≤ zPConst S (Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) δ *
      (Real.exp (-(7 / 8 * δ / 2 * S.dF y''.1 y'.1)) * ‖Z‖) := by
    unfold zPConst; positivity
  by_cases h0 : inC hM hR (q := q) y'.1 = 0
  · rw [gwZP_single_zero hme heM hD hq V y'.1 Z h0]
    exact (nrmB_le_of le_rfl fun x _ => by simp).trans hRHS
  set g : Fine → Mat := Qsd S V (hmulL (inC hM hR (q := q)) (Pi.single y'.1 Z)) with hgd
  have hy'c : dist (S.ef y'.1) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 := by
    have := inC_ne hM hR h0
    have := sM_pos (S := S) q.1
    linarith
  have hy'sc : (S.toDomSeq).sc y'.1 ≤ (q.1 : ℕ) + 1 := by
    have := sM_pos (S := S) q.1
    exact sc_le_of_near10 hD hq (by linarith)
  have hgsupp : ∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → g x' = 0 := by
    intro x' hx'
    rw [hgd, Qsd_val]
    have hb : bc S.toDomSeq x' ≠ y'.1 := by
      intro hb
      apply hx'
      have := mem_blk_bc (S := S) x'
      rw [hb] at this
      exact this
    change Ad _ (((inC hM hR (q := q) (bc S.toDomSeq x') : ℝ) : ℂ) • (Pi.single y'.1 Z : Fine → Mat)
      (bc S.toDomSeq x')) = 0
    rw [Pi.single_eq_of_ne hb]; simp [Ad]
  have hgb : ∀ x', ‖g x'‖ ≤ 2 * ‖Z‖ := by
    intro x'
    rw [hgd, Qsd_val]
    refine ((hWS _ (bc_mem_detB S x') x' _).2).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    change ‖((inC hM hR (q := q) (bc S.toDomSeq x') : ℝ) : ℂ) • (Pi.single y'.1 Z : Fine → Mat)
      (bc S.toDomSeq x')‖ ≤ ‖Z‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := inC_abs hM hR (q := q) (bc S.toDomSeq x')
    have h2 : ‖(Pi.single y'.1 Z : Fine → Mat) (bc S.toDomSeq x')‖ ≤ ‖Z‖ := by
      by_cases hb : bc S.toDomSeq x' = y'.1
      · rw [hb, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hb, norm_zero]; exact norm_nonneg _
    calc |inC hM hR (q := q) (bc S.toDomSeq x')| * ‖(Pi.single y'.1 Z : Fine → Mat) (bc S.toDomSeq x')‖
        ≤ 1 * ‖Z‖ := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = ‖Z‖ := one_mul _
  have hw : ∀ z', ‖Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) g z'‖ ≤
      Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') *
        Real.exp (-(7 / 8 * δ * S.dF (bc T.toDomSeq z') y'.1)) * (2 * ‖Z‖) := fun z' =>
    local_value hM hR (inD_of_inDdir S hM hR hD hq) hme heM hM3 V B u hu H hGp g y'.2 hy'c
      (by positivity) hgsupp hgb z'
  have hr := Zq_val_far hM hR (inD_of_inDdir S hM hR hD hq) hme heM V hU (fun y hy x _ Z => hWS y hy x Z)
    (fun y hy x _ Z => hWT y hy x Z) (fun z => dF_bc_le S z)
    (fun z => dF_bcT_le hM hR (inD_of_inDdir S hM hR hD hq) hme heM z)
    (fun z μ => ⟨(dF_nbr_le hRM2 z μ).1.trans (by norm_num), (dF_nbr_le hRM2 z μ).2.trans (by norm_num)⟩) hR1
    g (y' := y'.1) hy'c hy'sc hBs (by positivity : (0 : ℝ) ≤ 2 * ‖Z‖) (by positivity : (0 : ℝ) ≤ 7 / 8 * δ) hw y''
  rw [gwZP_apply hme heM hD hq V]
  refine hr.trans (le_of_eq ?_)
  unfold zPConst
  ring

end WalkFamilies
end CoreLean

end
