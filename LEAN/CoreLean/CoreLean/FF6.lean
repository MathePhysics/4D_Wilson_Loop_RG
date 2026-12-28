module

public import CoreLean.FF5
public import CoreLean.WalkFirstLocal
public import CoreLean.GWB2e

@[expose] public section

/-! # `lem:g-walks`: the block bound of `𝓕_□ = h_□G_□h_□` from sources to fields

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968, 9984): `𝓕_□` has the block bound `(b, 1, κ/2)`
in `□̃⁴`, `κ = ⅞δ_sf`. At a configuration `V` with the clipped kernel and its Hölder kernel of the local sequence of
`□`, inverse links doubling norms and the transports of all blocks doubling norms, the three single-block bounds
(`ff_val`, `ff_grad`, `ff_hold`) give `N_y(𝓕_□J) ≤ a₀^{-1}K a_yΣ_ze^{-(κ/2)d(y,z)}[J]_z` (`first_factor_fieldNorm4`).
At a configuration `𝐔` agreeing with `V` on the bonds of `□̃⁵`, `G_□` is the same (`vectorCubeGreen_locT`), and so is
`N_y` at the points `y` whose closed ball of radius `L^{j(y)}` meets `{h_□ ≠ 0}`: that ball lies in `□̃⁵`
(`near_of_close`, `fieldNorm4_congr`); at the other points `𝓕_□J` vanishes on the ball (`fieldNorm4_of_vanish`).
`𝓕_□` reads its argument through `h_□J` (`HL_rest`, `cutB`), and `HB_field4` gives the block bound.
* `gwF`, `fieldNorm4_congr`, `gwF_HB_frame`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse Transports

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`𝓕_□ = h_□G_□h_□`**, from `1`-forms to `1`-forms. -/
def gwF {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {G : GaugeGroup N}
    (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  HL (hWDir S hM hR hD q) * vectorCubeGreen hM hR hme heM hD hG U q * HL (hWDir S hM hR hD q)

omit [NeZero N] in
/-- **`N_y` of `1`-forms depends on the configuration near `Δ̃(y)` only.** -/
theorem fieldNorm4_congr {S : SeqDom} (hLT : 10 < S.L ^ S.mT) {U V : Config N (SequenceAverages.N0 S)} (β : ℝ)
    (y : Bp S) (u : Form1 N (SequenceAverages.N0 S))
    (hUV : ∀ μ x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf (x + unit _ μ) y.1 ≤ S.L ^ S.toDomSeq.sc y.1 → U μ x = V μ x) :
    retainedBlockNorm U β (.field 4) u y = retainedBlockNorm V β (.field 4) u y := by
  have hD : ∀ i μ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ (u i) x = Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (u i) x := by
    intro i μ x hx
    have h := hUV μ x hx.le (by have := Blocks.dinf_triangle (x + unit _ μ) x y.1; have := dinf_add_unit x μ; omega)
    simp only [Dfw, h]
  have hblk : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 :=
    fun x hx => by exact_mod_cast SFBounds.dinf_lt_of_blk S hx
  unfold retainedBlockNorm
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg sSup (Set.ext fun t => ?_)
    simp only [Set.mem_setOf_eq]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    have e : (fun j : Fin 4 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 (u j.1) x) =
        (fun j => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V j.2 (u j.1) x) :=
      funext fun j => hD j.1 j.2 x (hblk x hx)
    rw [e]
  · refine congrArg sSup (Set.ext fun t => ?_)
    simp only [Set.mem_setOf_eq]
    refine exists_congr fun k => exists_congr fun x => exists_congr fun x' => exists_congr fun γ => ?_
    refine and_congr_right fun hx => and_congr_right fun hx' => and_congr_right fun _ => and_congr_right fun hγ => ?_
    rw [hol_congr_ball hLT y hUV hγ hx hx', hD k.1 k.2 x hx, hD k.1 k.2 x' hx']

/-- The number `K` of `first_factor_fieldNorm4` for `𝓕_□`. -/
def ffK (S T : SeqDom) (N : ℕ) (Bv Bg Bh C1 C2 : ℝ) : ℝ :=
  ffv S T N Bv + ffg S T N Bv Bg C1 * (S.L : ℝ) ^ 2 * Real.exp (4 * (7 / 8 * dsf1 T N) * (S.L : ℝ) ^ 3) +
    96 * (S.L : ℝ) ^ 2 * (4 * ffh S T N Bv Bg Bh C1 C2 * (S.L : ℝ) ^ 2 *
      Real.exp (8 * (7 / 8 * dsf1 T N / 2) * (S.L : ℝ) ^ 3) +
      257 * (ffg S T N Bv Bg C1 * (S.L : ℝ) ^ 2 * Real.exp (4 * (7 / 8 * dsf1 T N) * (S.L : ℝ) ^ 3)))

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

omit [NeZero N] in
lemma HL_cutB4 {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (J : Form1 N (SequenceAverages.N0 S)) :
    HL (hWDir S hM hR hD q) (cutB (enl q 4) J) = HL (hWDir S hM hR hD q) J := by
  classical
  funext ν x
  rw [HL_apply, HL_apply]
  unfold hmul cutB
  by_cases h0 : hWDir S hM hR hD q x = 0
  · simp [h0]
  · simp [bc_mem_enl4 hD hq h0]

/-- **The block bound of `𝓕_□` in `□̃⁴`** at a configuration agreeing on `□̃⁵` with a configuration `V` carrying the
local kernels, the doubling inverse links and the doubling transports. -/
theorem gwF_HB_frame {G : GaugeGroup N} (hG : G.LieInput) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hM3 : 3 ≤ S.mM)
    (hRM : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hLT : 10 < S.L ^ S.mT)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (V : Config N (SequenceAverages.N0 S)) {Bv Bg Bh : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hBh : 0 ≤ Bh)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hK : ClippedVectorKernel (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
      (vectorCubeGreen hM hR hme heM hD hG V q) Bv Bg)
    (hKH : ClippedVectorGradientHolderKernel (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
      (vectorCubeGreen hM hR hme heM hD hG V q) β
      (7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N) Bh)
    (hLink : ∀ ν x (Z : Mat), ‖Ad (V ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖) (hVT : ∀ y, VectorBlockTransports S V y 2)
    (U : Config N (SequenceAverages.N0 S))
    (hUV : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = V μ x) :
    HasBlockBound (sourceKind1 (N := N) (S := S)) (fieldKind1 β) U (gwF hM hR hme heM hD hG U q) (enl q 4)
      (4 * ((SequenceAverages.a0 S)⁻¹ *
        ffK S (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N Bv Bg Bh C1 C2) / SequenceAverages.a0 S) 1
      (7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N / 2) := by
  classical
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hT
  set κ := 7 / 8 * dsf1 T N with hκd
  set h := hWDir S hM hR hD q with hhd
  have hκ : 0 ≤ κ := by have := dsf1_pos T N; rw [hκd]; positivity
  have ha0 := SequenceAverages.a0_pos S
  have hq' := inD_of_inDdir S hM hR hD hq
  have hGUV : vectorCubeGreen hM hR hme heM hD hG U q = vectorCubeGreen hM hR hme heM hD hG V q :=
    vectorCubeGreen_locT hme heM hD hG hq he hRMT hnT U V hUV
  have hFUV : gwF hM hR hme heM hD hG U q = gwF hM hR hme heM hD hG V q := by
    unfold gwF; rw [hGUV]
  -- the numbers
  have hBv' : 0 ≤ SequenceAverages.a0 S ^ 2 * Bv := mul_nonneg (sq_nonneg _) hBv
  have hmx : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hv0 : 0 ≤ ffv S T N Bv := by unfold ffv; positivity
  have hg0 : 0 ≤ ffg S T N Bv Bg C1 := by unfold ffg; positivity
  have hK0 := vghc_nonneg S.L N (C₁ := C1) (C₂ := C2) (ρ := κ) (Bv := Bv) (Bg := Bg) (B := Bh) (A := 2) (Z₀ := 1)
    (Zβ := 2 ^ 15 * (S.L : ℝ) ^ 2) hC10 hC20 hκ hBv hBg hBh (by norm_num) zero_le_one (by positivity)
  have hh0 : 0 ≤ ffh S T N Bv Bg Bh C1 C2 := by unfold ffh; positivity
  have hc : 0 ≤ (SequenceAverages.a0 S)⁻¹ * ffK S T N Bv Bg Bh C1 C2 := by
    have : 0 ≤ ffK S T N Bv Bg Bh C1 C2 := by unfold ffK; positivity
    positivity
  -- `𝓕_□` reads its argument through `h_□J`
  have hHr : ∀ J, HL h ((sourceKind1 (N := N) (S := S)).rest (enl q 4) J) = HL h J := fun J => HL_rest hD q J
  have hHc : ∀ J : Form1 N (SequenceAverages.N0 S), HL h (cutB (enl q 4) J) = HL h J := fun J => HL_cutB4 hD hq J
  refine HB_field4 U (gwF hM hR hme heM hD hG U q) (enl q 4) hc
    (fun J => by
      show HL h (vectorCubeGreen hM hR hme heM hD hG U q (HL h J)) =
        HL h (vectorCubeGreen hM hR hme heM hD hG U q (HL h ((sourceKind1 (N := N) (S := S)).rest (enl q 4) J)))
      rw [hHr])
    (fun J => by
      show HL h (vectorCubeGreen hM hR hme heM hD hG U q (HL h J)) =
        HL h (vectorCubeGreen hM hR hme heM hD hG U q (HL h (cutB (enl q 4) J)))
      rw [hHc])
    (fun J y hy i x hx => ?_) (fun J y hy => ?_)
  · -- vanishing off `□̃⁴`
    have h0 : h x = 0 := by
      by_contra hne
      have hd := near_of_close hM hR hq' hM3 (x2 := x) (x' := x) (y' := y.1) (p := y.1) (by exact_mod_cast hx)
        (by rw [SFBounds.dinf_self'' S]; omega) (dir_cutoff_ne_zero hM hR hD hne)
        (by rw [SFBounds.dinf_self'' S]; push_cast; positivity)
      apply hy
      have := sM_pos (S := S) q.1
      show dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
      push_cast; linarith
    show HL h _ i x = 0
    rw [HL_at, h0, Complex.ofReal_zero, zero_smul]
  · -- the bound
    rw [hFUV]
    have hRHS : 0 ≤ (SequenceAverages.a0 S)⁻¹ * ffK S T N Bv Bg Bh C1 C2 * aB S y *
        ∑ z : Bp S, Real.exp (-(κ / 2 * S.dF y.1 z.1)) * nrm4 J z := by
      have := aB_pos S y
      have : 0 ≤ ∑ z : Bp S, Real.exp (-(κ / 2 * S.dF y.1 z.1)) * nrm4 J z :=
        Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrm4_nonneg _ _)
      positivity
    by_cases hnear : ∃ x2 : Site (SequenceAverages.N0 S),
        (Blocks.dinf x2 y.1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 ∧ h x2 ≠ 0
    · obtain ⟨x2, hx2, hh⟩ := hnear
      have hh' := dir_cutoff_ne_zero hM hR hD hh
      have hin : ∀ x : Site (SequenceAverages.N0 S), Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
          x ∈ enl q 5 := by
        intro x hx
        have hx' : (Blocks.dinf x y.1 : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by
          have : (Blocks.dinf x y.1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by exact_mod_cast hx
          have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by positivity
          linarith
        have hd := near_of_close hM hR hq' hM3 hx2 (by rw [SFBounds.dinf_self'' S]; omega) hh' hx'
        show dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((5 : ℕ) + 1 : ℝ) * sM S q.1
        have := sM_pos (S := S) q.1
        push_cast; linarith
      change retainedBlockNorm U β (.field 4) (gwF hM hR hme heM hD hG V q J) y ≤ _
      rw [fieldNorm4_congr hLT β y _ (V := V) fun μ x h1 h2 => hUV μ x (hin x h1) (hin _ h2)]
      refine (first_factor_fieldNorm4 hLT hRM V hβ0.le hβ1 (gwF hM hR hme heM hD hG V q) hv0 hg0 hh0
        (by positivity) le_rfl
        (fun J z hz A hA hJA y x hx => ff_val hme heM hD hG hML hq V hBv hBg hK J z hz A hA hJA y x hx)
        (fun i μ J w z hz A hA hJA x hx => by
          refine (ff_grad hme heM hD hG hML hq hRMT hC10 hC1 V hBv hBg hK i μ J w z hz A hA hJA x hx).trans ?_
          have hw := aB_pos S w
          have hE : Real.exp (-(κ * S.dF w.1 z.1)) ≤ Real.exp (-(κ / 2 * S.dF w.1 z.1)) :=
            Real.exp_le_exp.2 (by linarith only [mul_nonneg hκ (S.dF_nonneg w.1 z.1)])
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) hA)
        (fun i μ J p z hz A hA hJA => ff_hold hme heM hD hG hML hM3 hRM hq hRMT hC10 hC1 hC20 hC2 V hBv hBg hBh
          hβ0 hβ1 hK hKH hLink hVT i μ J p z hz A hA hJA)
        y (hVT y) J).trans (le_of_eq ?_)
      unfold ffK
      ring
    · push Not at hnear
      refine (fieldNorm4_of_vanish β y _ fun i x hx => ?_).trans hRHS
      show HL h _ i x = 0
      rw [HL_at, hnear x (by exact_mod_cast hx), Complex.ofReal_zero, zero_smul]

end WalkFamilies
end CoreLean

end
