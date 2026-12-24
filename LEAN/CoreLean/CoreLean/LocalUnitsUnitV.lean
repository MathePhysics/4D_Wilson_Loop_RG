module

public import CoreLean.LocalUnitsProjPart

@[expose] public section

/-! # `lem:local-units`(iii): the bound of the unit `𝒱_□`

BALABAN_CORE.tex, l. 10051: "So `‖𝒱_□𝔰‖_{∞,Δ(y)} ≤ (2C_cmC_h + 8B_g)B_d(β)C' sup_{y'}[𝔰]_{y'}` for `y ∈ 𝐁 ∩ □`." Here
`𝒱_□𝔰 = K(h_□)v − h_□(DPD^*)_□v` at the bonds of `Ω_D`, `v = G_□h_□f_𝔰 = G_Vf(V; 𝔰')` (`vgreen_eq`), and at a bond
`(x, μ)` of `Ω_D` (`unitV_value_le`):

* `‖K(h_□)v(x, μ)‖ ≤ 3C_cm(C_h/s_j)A/ā²` (`commutator_at_pair`), `ā = a₀L^{j−1}`;
* `|h_□(x)|‖(DPD^*)_□v(x, μ)‖ ≤ B_g·8L²A/ā³` where `h_□(x) ≠ 0` (`projPart_eq_frame`, `dpd_value_le`, the spacing of the
  local sequence at `x` being at least `ā`, `spacing_ge_near`);
* `A = B_d·Ns(𝔰') ≤ B_d(a₀L^{j+1})³(21 + 27K_h)M` (`divAt_green_weight_one`, `cube_source_norm_le`), and
  `(a₀L^{j+1})³ ≤ L⁶ā³`, `ā ≤ s_j`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
include hme heM in
/-- **A site of `Ω_D` where `h_□` does not vanish lies in the Dirichlet domain of the local sequence of `□`**: it lies
within `3s_j ≤ ρ₀` of the centre (`near_of_h_ne`; `ρ₀ ≥ 5s_j`). -/
lemma mem_scalarCubeDir_of_h {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {x : Site (SequenceAverages.N0 S)} (hh : hWDir S hM hR hD q x ≠ 0) (hxΩ : S.ef x ∈ ΩD) :
    x ∈ scalarCubeDir (S := S) hM hR hme heM hD q := by
  rw [scalarCubeDir_eq hM hR hme heM hD hq]
  refine ⟨hxΩ, ?_⟩
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤
    (cubeLoc hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)).ρ 0
  have h3 := near_of_h_ne hD hh (w := x) (by rw [dinf_self'']; omega)
  have hρ : (cubeLoc hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)).ρ 0 =
      (5 + ((0 : ℕ) : ℝ)) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i := rfl
  have hsum : 0 ≤ ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
    Finset.sum_nonneg fun i _ => (Lattices.sp_pos (k := S.k) S.Lpos i).le
  have hs := sM_pos (S := S) q.1
  have hLe : (0 : ℝ) ≤ ((S.L ^ e : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [hρ, Nat.cast_zero, add_zero]
  have hprod := mul_nonneg (mul_nonneg (zero_le_two (α := ℝ)) hLe) hsum
  linarith only [h3, hs, hprod]

/-- The constant of the bound of `𝒱_□`: `(3C_cmC_hL⁶ + 8B_gL⁸)B_d(21 + 27K_h)`. -/
def unitCv (C1 C2 CΔ C_Q Bg Bd : ℝ) (L N : ℕ) : ℝ :=
  (3 * retainedVectorCommutatorConstant L N CΔ C_Q * unitCh C1 C2 L * (L : ℝ) ^ 6 + 8 * Bg * (L : ℝ) ^ 8) * Bd *
    (21 + 27 * unitKh C1 L)

include hme heM in
/-- **The field of the unit `𝒱_□`** (core l. 10047): `G_□h_□f_𝔰 = G_Vf(V; 𝔰')`, `𝔰' = (h_□K, h_□ψ, h_□p + c)`, if `𝐔`
and the frame `V` agree on the bonds of `nearD D` (the identity of `unitU_eq` without the outer factor `h_□`). -/
lemma vgreen_eq {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {m : ℕ} (hm : m ≤ m') (U V : Config N (SequenceAverages.N0 S))
    (hRM : 2 * ((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L : ℝ) ≤
      (((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).R *
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L ^
          (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) + 4 ≤
      MultiscaleAverages.nn (hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm))
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mT
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).k l)
    (hWideD : WideDom (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hUV : ∀ μ x, x ∈ nearD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (scalarCubeDir (S := S) hM hR hme heM hD q) → U μ x = V μ x)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) (fSource U s)) =
      GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
        (fun W => LogM (W : Mat)) V 1 (scalarCubeDir (S := S) hM hR hme heM hD q) (PairConcrete.aC_ne _)
        (landauDivergenceCurrent (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V
          (fun μ ν x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.1 μ ν x)
          (fun x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.1 x)
          ((fun μ x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.2 μ x) +
            WalkLocal.leibnizC (PairConcrete.aC S) U (hWDir S hM hR hD q) s.1 s.2.1)) := by
  obtain ⟨K, ψ, p⟩ := s
  rw [HL_fSource_eq, vectorCubeGreen_eq_GsD hM hR hme heM hD hG U hq hm, GsD_frame_congr hG hRM hn hWideD hUV]
  exact GsD_current_frame hG (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hUV V _ _ _

/-- **`𝒱_□𝔰` at a bond of `Ω_D`**: `K(h_□)v − h_□(x)(DPD^*)_□v` with `v = G_□h_□f_𝔰`. -/
lemma unitV_apply {G : GaugeGroup N} (hG : G.LieInput) (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ) :
    unitV (hD := hD) hme heM hG q U s μ x =
      retainedVectorCommutator hG U (hWDir S hM hR hD q)
          (vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) (fSource U s))) μ x -
        ((hWDir S hM hR hD q x : ℝ) : ℂ) • vectorCubeProjectionPart hM hR hme heM hD hG U q
          (vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) (fSource U s))) μ x := by
  show (bondsOf (S.ef ⁻¹' ΩD) μ).indicator _ x = _
  rw [Set.indicator_of_mem hx]
  rfl

omit [NeZero N] in
/-- The arithmetic of the bound of `𝒱_□`: with `A = P₀(a₀L^{j+1})³`, `ā = a₀L^{j−1} ≤ s_j`,
`3C(C_h/s_j)A/ā² + 8B_gL²A/ā³ ≤ (3CC_hL⁶ + 8B_gL⁸)P₀`. -/
lemma unitV_arith (L : ℕ) (hL1 : (1 : ℝ) ≤ L) {a0 s C Ch Bg P0 : ℝ} (j : ℕ) (ha0 : 0 < a0)
    (hs : a0 * (L : ℝ) ^ (j - 1) ≤ s) (hC : 0 ≤ C) (hCh : 0 ≤ Ch) (hBg : 0 ≤ Bg) (hP0 : 0 ≤ P0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ≤ 3 * C * (Ch / s) * (P0 * (a0 * (L : ℝ) ^ (j + 1)) ^ 3 / (a0 * (L : ℝ) ^ (j - 1)) ^ 2))
    (ht₂ : t₂ ≤ Bg * (8 * (L : ℝ) ^ 2 * (P0 * (a0 * (L : ℝ) ^ (j + 1)) ^ 3)) / (a0 * (L : ℝ) ^ (j - 1)) ^ 3) :
    t₁ + t₂ ≤ (3 * C * Ch * (L : ℝ) ^ 6 + 8 * Bg * (L : ℝ) ^ 8) * P0 := by
  set ā := a0 * (L : ℝ) ^ (j - 1) with hādef
  have hā : 0 < ā := mul_pos ha0 (pow_pos (by linarith) _)
  have hs0 : 0 < s := hā.trans_le hs
  have hLL : a0 * (L : ℝ) ^ (j + 1) ≤ (L : ℝ) ^ 2 * ā := by
    have h1 : (L : ℝ) ^ (j + 1) ≤ (L : ℝ) ^ 2 * (L : ℝ) ^ (j - 1) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hL1 (by omega)
    calc a0 * (L : ℝ) ^ (j + 1) ≤ a0 * ((L : ℝ) ^ 2 * (L : ℝ) ^ (j - 1)) := mul_le_mul_of_nonneg_left h1 ha0.le
      _ = _ := by rw [hādef]; ring
  have hc3 : (a0 * (L : ℝ) ^ (j + 1)) ^ 3 ≤ (L : ℝ) ^ 6 * ā ^ 3 := by
    calc (a0 * (L : ℝ) ^ (j + 1)) ^ 3 ≤ ((L : ℝ) ^ 2 * ā) ^ 3 := pow_le_pow_left₀ (by positivity) hLL 3
      _ = _ := by ring
  have h1 : P0 * (a0 * (L : ℝ) ^ (j + 1)) ^ 3 / ā ^ 2 ≤ P0 * (L : ℝ) ^ 6 * ā := by
    rw [div_le_iff₀ (pow_pos hā 2)]
    calc P0 * (a0 * (L : ℝ) ^ (j + 1)) ^ 3 ≤ P0 * ((L : ℝ) ^ 6 * ā ^ 3) := mul_le_mul_of_nonneg_left hc3 hP0
      _ = _ := by ring
  have h2 : Ch / s * (P0 * (a0 * (L : ℝ) ^ (j + 1)) ^ 3 / ā ^ 2) ≤ Ch * (P0 * (L : ℝ) ^ 6) := by
    calc Ch / s * (P0 * (a0 * (L : ℝ) ^ (j + 1)) ^ 3 / ā ^ 2) ≤ Ch / s * (P0 * (L : ℝ) ^ 6 * ā) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hCh hs0.le)
      _ = Ch * (P0 * (L : ℝ) ^ 6) * (ā / s) := by ring
      _ ≤ Ch * (P0 * (L : ℝ) ^ 6) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hs0).2 hs) (by positivity)
      _ = _ := mul_one _
  have h3 : Bg * (8 * (L : ℝ) ^ 2 * (P0 * (a0 * (L : ℝ) ^ (j + 1)) ^ 3)) / ā ^ 3 ≤
      8 * Bg * (L : ℝ) ^ 8 * P0 := by
    rw [div_le_iff₀ (pow_pos hā 3)]
    calc Bg * (8 * (L : ℝ) ^ 2 * (P0 * (a0 * (L : ℝ) ^ (j + 1)) ^ 3)) ≤
          Bg * (8 * (L : ℝ) ^ 2 * (P0 * ((L : ℝ) ^ 6 * ā ^ 3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc3 hP0)
            (by positivity)) hBg
      _ = _ := by ring
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * C)
  calc t₁ + t₂ ≤ 3 * C * (Ch / s) * (P0 * (a0 * (L : ℝ) ^ (j + 1)) ^ 3 / ā ^ 2) + 8 * Bg * (L : ℝ) ^ 8 * P0 :=
        add_le_add ht₁ (ht₂.trans h3)
    _ ≤ 3 * C * (Ch * (P0 * (L : ℝ) ^ 6)) + 8 * Bg * (L : ℝ) ^ 8 * P0 := by
        rw [mul_assoc (3 * C)]
        exact add_le_add h4 le_rfl
    _ = _ := by ring

include hme heM in
/-- **The bound `eq:one-cube` of the unit `𝒱_□`** (core l. 10051, `p = 0`): at a bond `(x, μ)` of `Ω_D`,
`‖𝒱_□𝔰(x, μ)‖ ≤ (3C_cmC_hL⁶ + 8B_gL⁸)B_d(21 + 27K_h)M`, where `M` bounds `[𝔰]_{y'}` on `𝐁 ∩ □̃⁴`, at a pair given by
the frame `𝐔 = (e^{iB})^u` on `□̃⁵`, small on `□̃⁹`, with the kernel bound of `Q` at the layer bonds near `□`, and the
data of `prop:divergence-operators` and `lem:global-bounds` for the local sequence of `□` at its frame `V`. -/
theorem unitV_value_le {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m') (hLT : 10 < S.L ^ S.mT)
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (hmM : 2 ≤ S.mM)
    (U U' V : Config N (SequenceAverages.N0 S)) (X : Form1 N (SequenceAverages.N0 S))
    (Ω : Set (Tor (ellT S.L S.mT))) (hΩ : ∀ z, S.ef z ∈ Ω → S.ef z ∈ ΩD)
    (hDΩ : scalarCubeDir (S := S) hM hR hme heM hD q = S.ef ⁻¹' Ω)
    (hVdef : V = AverageHolo.moveC U'
      (truncD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) (S.ef ⁻¹' Ω) X))
    {K₀ : Form2 N (SequenceAverages.N0 S)} {ψ₀ : Form0 N (SequenceAverages.N0 S)}
    {p₀ : Form1 N (SequenceAverages.N0 S)} {δ Bg θ Bd κ γb CT α₁ β γ CQ : ℝ}
    (hDiv : RetainedDivergenceOperatorsAt (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      hG Ω U' X K₀ ψ₀ p₀ δ Bg θ Bd κ γb CT α₁ β γ CQ)
    (hδ : 0 ≤ δ) (hBd : 0 ≤ Bd) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {rG BG : ℝ} (hrG : 0 ≤ rG) (hBG : 0 ≤ BG)
    (hGreen : RetainedGlobalGreenClaims (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      hG Ω V rG BG)
    (hRM8 : 8 * ((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L : ℝ) ^ 2 ≤
      (((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).R *
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L ^
          (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mM : ℕ) : ℝ))
    (hVc : ∀ μ x, V μ x ∈ G.complexified)
    (hTr : ∀ y : Bp (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm),
      VectorBlockTransports (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V y 2)
    (hRMT : 2 * ((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L : ℝ) ≤
      (((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).R *
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L ^
          (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) + 4 ≤
      MultiscaleAverages.nn (hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm))
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mT
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).k l)
    (hWideD : WideDom (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hUVn : ∀ μ x, x ∈ nearD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (scalarCubeDir (S := S) hM hR hme heM hD q) → U μ x = V μ x)
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (B B' : Form1 N (SequenceAverages.N0 S)) {ε : ℝ} (hε : 0 ≤ ε)
    (hB : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B μ x‖ ≤ ε)
    (hB' : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B' μ x‖ ≤ ε)
    (hU : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      U.val b = ((RetainedUnit.W2 (0 : Form1 N _) B).gauge u).val b)
    (hV : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      V.val b = ((RetainedUnit.W2 (0 : Form1 N _) B').gauge u).val b)
    (hsmall : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * ε ≤ 1 / 2)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    {α αs cs : ℝ} (hα : 0 ≤ α) (hαs : 0 ≤ αs) (hSmall : WalkLocal.SmallOn G S q.1 (enl q 9) U α αs)
    (hSum : α + αs ≤ cs) (hcs : 640 * cs ≤ 1)
    (hQb : ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q 4 →
      ∀ A : Form1 N (SequenceAverages.N0 S), ‖SFBounds.Qat S U A (BlockFormDirichlet.LayerBump.rowIndex S c)‖ ≤
        2 * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ *
          ∑ b ∈ SFBounds.Bq S c.scale (BlockFormDirichlet.LayerBump.initialFine S c) c.1.2.2, ‖A b.2 b.1‖)
    {CΔ C_Q : ℝ} (hCΔ : 252 * (N * Real.sqrt N) ≤ CΔ) (hC_Q : 16 ≤ C_Q)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    {M : ℝ} (hM0 : 0 ≤ M) (hS : ∀ y' : WalkLocal.Bp S, y'.1 ∈ enl q 4 → (divKind β).blk U s y' ≤ M)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ) :
    ‖unitV (hD := hD) hme heM hG q U s μ x‖ ≤ unitCv C1 C2 CΔ C_Q BG Bd S.L N * M := by
  classical
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hs := sM_pos (S := S) q.1
  -- the source `𝔰'` and the Green norm of `w = G_Vf(V; 𝔰')`
  set K' : Form2 N (SequenceAverages.N0 S) := fun μ ν x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.1 μ ν x with hK'
  set ψ' : Form0 N (SequenceAverages.N0 S) := fun x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.1 x with hψ'
  set p' : Form1 N (SequenceAverages.N0 S) := (fun μ x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.2 μ x) +
    WalkLocal.leibnizC (PairConcrete.aC S) U (hWDir S hM hR hD q) s.1 s.2.1 with hp'
  have hNs := cube_source_norm_le hme heM hD hq hm (by omega) U V u hu B B' hε hB hB' hU hV hsmall hC10 hC1 hβ1 s hM0
    hS
  have hGr := divAt_green_weight_one hG hDiv hδ K' ψ' p'
  dsimp only at hGr
  have hF : landauFieldNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V (fun _ => 1)
      (GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
        (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' Ω) (PairConcrete.aC_ne _)
        (landauDivergenceCurrent (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V K' ψ' p')) ≤
      Bd * retainedDivergenceOperatorSourceNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
        V (fun _ => 1) β K' ψ' p' := by
    subst hVdef
    exact hGr.1
  have hKh0 : 0 ≤ unitKh C1 S.L := by
    unfold unitKh
    have : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
    positivity
  set P0 : ℝ := Bd * (21 + 27 * unitKh C1 S.L) * M with hP0def
  have hP0 : 0 ≤ P0 := by positivity
  set A : ℝ := P0 * (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) ^ 3 with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hFA : landauFieldNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V (fun _ => 1)
      (GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
        (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' Ω) (PairConcrete.aC_ne _)
        (landauDivergenceCurrent (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V K' ψ' p')) ≤
      A := by
    refine hF.trans ((mul_le_mul_of_nonneg_left hNs hBd).trans_eq ?_)
    rw [hAdef, hP0def]
    unfold unitKh
    ring
  -- the identity of `𝒱_□𝔰` at the bond
  rw [unitV_apply hme heM hD hG q U s μ x hx, vgreen_eq hme heM hD hG hq hm U V hRMT hnT hWideD hUVn s]
  have hvP : piF1 hG (scalarCubeDir (S := S) hM hR hme heM hD q)
      (GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
        (fun W => LogM (W : Mat)) V 1 (scalarCubeDir (S := S) hM hR hme heM hD q) (PairConcrete.aC_ne _)
        (landauDivergenceCurrent (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V K' ψ' p')) =
      GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
        (fun W => LogM (W : Mat)) V 1 (scalarCubeDir (S := S) hM hR hme heM hD q) (PairConcrete.aC_ne _)
        (landauDivergenceCurrent (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V K' ψ' p') :=
    CompressedInverse.P_cinv (piF1_idem hG _) _
  -- the projection part
  have hproj : ‖((hWDir S hM hR hD q x : ℝ) : ℂ) • vectorCubeProjectionPart hM hR hme heM hD hG U q
      (GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
        (fun W => LogM (W : Mat)) V 1 (scalarCubeDir (S := S) hM hR hme heM hD q) (PairConcrete.aC_ne _)
        (landauDivergenceCurrent (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V K' ψ' p'))
        μ x‖ ≤ BG * (8 * (S.L : ℝ) ^ 2 * A) / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 3 := by
    have hā : 0 < SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) :=
      mul_pos ha0 (pow_pos (by exact_mod_cast S.Lpos) _)
    have hR0 : 0 ≤ BG * (8 * (S.L : ℝ) ^ 2 * A) / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 3 := by
      positivity
    by_cases hh : hWDir S hM hR hD q x = 0
    · rw [hh, Complex.ofReal_zero, zero_smul, norm_zero]
      exact hR0
    have hxV : U μ x = V μ x := hUVn μ x (mem_nearD_of_mem (mem_scalarCubeDir_of_h hme heM hD hq hh hx.1))
    rw [projPart_eq_frame hme heM hD hG hq hm hRMT hnT hWideD U V hUVn hVc _ hvP μ x hxV, hDΩ]
    have hpu : 0 ≤ hWDir S hM hR hD q x ∧ hWDir S hM hR hD q x ≤ 1 := (toDomainsDirichlet S hM hR hD).pu_mem q _
    have hvΩ := hvP
    rw [hDΩ] at hvΩ
    have hd := dpd_value_le hG (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) Ω V hrG hGreen hRM8
      hVc hTr _ hvΩ hA0 hFA μ x
    have hxc := near_of_h_ne hD hh (w := x) (by rw [dinf_self'']; omega)
    have hsp := spacing_ge_near hme heM hD hq hm hxc
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |hWDir S hM hR hD q x| ≤ 1 := abs_le.2 ⟨by linarith [hpu.1], hpu.2⟩
    rw [le_div_iff₀ (pow_pos hā 3)]
    have hcube := pow_le_pow_left₀ hā.le hsp 3
    calc |hWDir S hM hR hD q x| *
          ‖D0L (PairConcrete.aC (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)) V
            (PsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
              (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' Ω)
              (Ds1L (PairConcrete.aC (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)) V
                (GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
                  (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' Ω) (PairConcrete.aC_ne _)
                  (landauDivergenceCurrent (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
                    V K' ψ' p')))) μ x‖ *
          (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 3
        ≤ 1 * ‖D0L (PairConcrete.aC (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)) V
            (PsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
              (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' Ω)
              (Ds1L (PairConcrete.aC (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)) V
                (GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
                  (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' Ω) (PairConcrete.aC_ne _)
                  (landauDivergenceCurrent (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
                    V K' ψ' p')))) μ x‖ *
          WalkLocal.vectorBlockSpacing (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) x ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_right habs (norm_nonneg _)) hcube (by positivity) (by positivity)
      _ ≤ BG * (8 * (S.L : ℝ) ^ 2 * A) := by
          rw [one_mul, mul_comm]
          exact hd
  -- the commutator part
  have hε1 : ε ≤ 1 / 4 := by
    have hp : (3 : ℝ) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by
      have h3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
      exact h3.trans (le_self_pow₀ hL1 (by omega))
    nlinarith
  have hUVΩ : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' Ω) → U μ x = V μ x := by
    rw [← hDΩ]
    exact hUVn
  have hv0 : ∀ i z, z ∉ S.ef ⁻¹' Ω →
      (GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
        (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' Ω) (PairConcrete.aC_ne _)
        (landauDivergenceCurrent (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V K' ψ' p'))
        i z = 0 := fun i z hz =>
    GsD_out hG (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V 1 (S.ef ⁻¹' Ω) _ _ i hz
  have hcomm := commutator_at_pair hme heM hD hG hq hm hML hRMS hmM U V u hu B hε hε1 hB hU hα hαs hSmall hSum hcs
    hQb hC10 hC1 hC20 hC2 hCΔ hC_Q (S.ef ⁻¹' Ω) hUVΩ _ hv0 hA0 hFA μ x hx
  rw [hDΩ]
  rw [hDΩ] at hproj
  have hC : 0 ≤ retainedVectorCommutatorConstant S.L N CΔ C_Q := by
    have hCΔ0 : 0 ≤ CΔ := (by positivity : (0 : ℝ) ≤ 252 * (N * Real.sqrt N)).trans hCΔ
    unfold retainedVectorCommutatorConstant
    exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hCΔ0))
      (mul_nonneg (by positivity) (by linarith))
  have hCh : 0 ≤ unitCh C1 C2 S.L := by
    unfold unitCh
    positivity
  have hsā : SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) ≤ sM S q.1 := by
    have h1 : (S.L : ℝ) ^ ((q.1 : ℕ) - 1) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL1 (by omega)
    have := pow_succ_a0_le (S := S) q.1 hM
    nlinarith
  refine (norm_sub_le _ _).trans ?_
  have hfin := unitV_arith S.L hL1 q.1 ha0 hsā hC hCh hBG hP0 hcomm hproj
  calc _ ≤ _ := hfin
    _ = unitCv C1 C2 CΔ C_Q BG Bd S.L N * M := by
        rw [hP0def]
        unfold unitCv
        ring

end WalkFamilies
end CoreLean

end
