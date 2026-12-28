module

public import CoreLean.GWB2e

@[expose] public section

/-! # `lem:g-walks`: the block bound of `𝒢_□` at the configurations small on `□̃⁹`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): `𝒢_□ = D^*h_□G_□h_□` has the block bound
`(b_𝒢, 1, 7δ_sf/8)` in `□̃⁴` as a map from sources (`1`-forms) to sources at every configuration small on `□̃⁹` with
`α + α₁ ≤ c`. The number `b_𝒢 = gwGb` is that of `g_BB` (`4(4a₀√NBe^{2κ}Le^{ε+κ} + 2K_h√NAe^{2κ})e^{2κ}`, times `4/a₀²`
from `gwG_HB_of_BB`), with `A`, `B` the numbers of the local `G_□` at `ε = 18L²c` and `K_h = 776max(C, 3)L + 3`.
* `gwGb`, `gwG_HB_adm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse BlockCalc

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The number of the block bound of `𝒢_□`.** -/
def gwGb (S T : SeqDom) (N : ℕ) (Kh A B κ : ℝ) : ℝ :=
  4 * (4 * (4 * (2 * (SequenceAverages.a0 S * Real.sqrt N * B * Real.exp (2 * κ) * 2) * T.L *
      Real.exp (Real.log T.L / (((T.R * T.L ^ T.mM : ℕ)) : ℝ) + κ) +
    Kh * (Real.sqrt N * A * Real.exp (2 * κ) * 2)) * Real.exp (2 * κ))) / SequenceAverages.a0 S ^ 2

/-- **The block bound of `J ↦ D^*(h_□G_□h_□J)`** from the value and gradient kernels of the local operator `G_□` on any
Dirichlet set `Ω_q` (`g_BB`; the kernel of the values with vanishing second source). -/
theorem gOpX_BB_of_kernel {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : Cube S hM hR}
    (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {Ωq : Set (Site (SequenceAverages.N0 S))} {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) {Bv Bg Ch : ℝ}
    (hK : ClippedVectorKernel (cubeT hM hR hq hme heM) V
      (GsD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 Ωq
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeT hM hR hq hme heM)).ne')) Bv Bg)
    (h : Site (SequenceAverages.N0 S) → ℝ) (hCh : 0 ≤ Ch) (hh : ∀ x, |h x| ≤ 1)
    (hmC : ∀ μ z, |h (z - unit _ μ) - h z| * ((cubeT hM hR hq hme heM).L : ℝ) ^
      ((cubeT hM hR hq hme heM).toDomSeq).sc z ≤ Ch)
    (hU : ∀ μ x (Z : Mat), ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hRMT : 2 * ((cubeT hM hR hq hme heM).L : ℝ) ≤
      (((cubeT hM hR hq hme heM).R * (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ))
    (hfar : ∀ x, 3 / 4 * sM S q.1 < dist (S.ef (bc S.toDomSeq x)) (cubeC hM hR (q := q)) →
      h x = 0 ∧ ∀ μ, h (x - unit _ μ) = 0) :
    let T := cubeT hM hR hq hme heM
    let A := |SequenceAverages.a0 T ^ 2 * Bv|
    let B := |SequenceAverages.a0 T * Bg|
    let κ := 7 / 8 * dsf1 T N
    BB (aB S) (dB S) (gOpX hM hR hq hme heM Ωq hG V h) (nrmB1 S) (nrmB S)
      (Finset.univ.filter fun y : Bp S => dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 3 / 4 * sM S q.1) Finset.univ
      (4 * (4 * (2 * (SequenceAverages.a0 S * Real.sqrt N * B * Real.exp (2 * κ) * 2) * T.L *
          Real.exp (Real.log T.L / (((T.R * T.L ^ T.mM : ℕ)) : ℝ) + κ) +
        Ch * (Real.sqrt N * A * Real.exp (2 * κ) * 2)) * Real.exp (2 * κ))) 1 κ := by
  intro T A B κ
  have hκ : 0 ≤ κ := mul_nonneg (by norm_num) (dsf1_pos T N).le
  refine g_BB hM hR hq hme heM hG V h (abs_nonneg _) (abs_nonneg _) hκ hCh hh hmC hU hRMT hfar ?_ ?_
  · intro y y' z hy hy' hz J F hF hJ hJF
    have e : HAdd.hAdd (α := Form1 N (SequenceAverages.N0 T)) (β := Form1 N (SequenceAverages.N0 T))
        (γ := Form1 N (SequenceAverages.N0 T)) J (DsUc V (0 : Fin 4 → Form1 N (SequenceAverages.N0 T))) = J := by
      funext μ x
      simp only [Pi.add_apply, DsUc, Dbw, Pi.zero_apply, Ad]
      simp
    have h1 := hK.values hy hy' hz (J := J) (K := 0) (F := F) (Γ := 0) hF le_rfl hJ (fun _ _ _ _ => rfl) hJF
      (fun μ x => by simp [nsq, hs2, ntr])
    rw [e] at h1
    exact h1.trans (ab_le _ _ _ _ (Real.exp_pos _).le (by positivity))
  · intro y y' z hy hy' hz J F hF hJ hJF ν
    refine (hK.gradient hy hy' hz hF hJ hJF ν).trans ?_
    rw [add_zero]
    exact ab_le _ _ _ _ (Real.exp_pos _).le (by positivity)

/-- **The block bound of `𝒢_□` in `□̃⁴`** at the configurations small on `□̃⁹`. -/
theorem gwG_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ C : ℝ, 0 ≤ C ∧
      ∀ S : SeqDom, hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {q : Cube S hM hR}
        (hq : (toDomainsDirichlet S hM hR hD).InD q),
        2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
          (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
              (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ) →
        (∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
          MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l) →
      ∀ (U : Config N (SequenceAverages.N0 S)) {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c →
        smallCfg G q.1 (enl q 9) U α α₁ →
        HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind U (gwG hG hM hR hme heM hD U q) (enl q 4)
          (gwGb S (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N (776 * max C 3 * S.L + 3)
            (gwA (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c))
            (gwB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW₂ CW'₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * c))
            (7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)) 1
          (7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, hKer⟩ := clipped_cube_vector_estimates_of_agree G hGc hG hconn
    (2 * h₀ + 1) hL3
  obtain ⟨cG, hcG, hGlob⟩ := frame_global G hGc hG hconn h₀ hh₀
  obtain ⟨C, hC0, hC⟩ := prof_lip
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = ((2 * h₀ + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = min cG (min (1 / 32) (a / (18 * Lr ^ 2))) := ⟨_, rfl⟩
  have hccpos : 0 < cc := by rw [hcc]; exact lt_min hcG (lt_min (by norm_num) (by positivity))
  refine ⟨m₀, hm₀, cc, hccpos, KoW, CW', Koₜ, Cₜ, KoW, CW', Koₜ, Cₜ, C, hC0, ?_⟩
  intro S hSh hRM hnn hML hM hR e m' hme heM he hm hRe ΩD hD hWD q hq hRMT hnT U α α₁ hα hα₁ hc hU
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hcG' : α + α₁ ≤ cG := hc.trans (hcc ▸ min_le_left _ _)
  have h32 : cc ≤ 1 / 32 := hcc ▸ (min_le_right _ _).trans (min_le_left _ _)
  have haK' : 18 * (S.L : ℝ) ^ 2 * cc ≤ a := by
    have h1 : cc ≤ a / (18 * Lr ^ 2) := hcc ▸ (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 < 18 * Lr ^ 2 := by positivity
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hSmallU : SmallOn G S q.1 (enl q 9) U α α₁ := smallOn_of_smallCfg hU
  obtain ⟨V, hVU, -, hVl, -, -⟩ := hGlob S hSh hRM hnn hM hR hme heM hD hq U hα hα₁ hcG' hU
  have hSmallV : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α α₁ :=
    smallOn_congr (hSmallU.mono (tcube_mono S q.1 _ (by norm_num))) hVU
  have hSmallV' : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V (cc - α₁) α₁ :=
    hSmallV.le_params (by linarith) le_rfl
  have hUV : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = V μ x :=
    fun μ x h1 h2 => (hVU μ x h1 h2).symm
  have hh : ∀ x, |hWDir S hM hR hD q x| ≤ 1 := fun x => by
    have h' : 0 ≤ hWDir S hM hR hD q x ∧ hWDir S hM hR hD q x ≤ 1 :=
      (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
    rw [abs_of_nonneg h'.1]
    exact h'.2
  have hKh : (0 : ℝ) ≤ 776 * max C 3 * S.L + 3 := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have hK := hKer S hSL hM hR hme heM he hm hRe' hD Fact.out V V (fun _ _ _ => rfl) (cc - α₁) α₁ (by linarith) hα₁
    (by rw [sub_add_cancel]; exact h32) (by rw [sub_add_cancel]; exact haK') q hq hSmallV'
  dsimp only at hK
  simp only [sub_add_cancel] at hK
  have hBB := gOpX_BB_of_kernel hM hR (inD_of_inDdir S hM hR hD hq) hme heM hG V hK (hWDir S hM hR hD q) hKh hh
    (hmC_cubeT hme heM hD hq hC0 hC) (fun μ x Z => (hVl μ x Z).2) hRMT (fun x hx => hW_far hD hML hq x hx)
  have hA : 0 ≤ gwA (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cc) :=
    abs_nonneg _
  have hB : 0 ≤ gwB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ
      (18 * (S.L : ℝ) ^ 2 * cc) := abs_nonneg _
  have hκ : 0 ≤ 7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N :=
    mul_nonneg (by norm_num) (dsf1_pos _ N).le
  have ha0 := SequenceAverages.a0_pos S
  have hb : 0 ≤ 4 * (4 * (2 * (SequenceAverages.a0 S * Real.sqrt N *
      gwB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cc) *
      Real.exp (2 * (7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)) * 2) *
      ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) *
      Real.exp (Real.log (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L /
        ((((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ)) : ℝ) +
        7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N) +
      (776 * max C 3 * S.L + 3) * (Real.sqrt N *
        gwA (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cc) *
        Real.exp (2 * (7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)) * 2)) *
      Real.exp (2 * (7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N))) := by
    positivity
  have hXo : ∀ y ∈ Finset.univ.filter (fun y : Bp S => dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 3 / 4 * sM S q.1),
      y.1 ∈ enl q 4 := fun y hy => by
    have h1 := (Finset.mem_filter.1 hy).2
    have hs := sM_pos (S := S) q.1
    show dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith
  have hHB := gwG_HB_of_BB hme heM hD hG V hq hXo hb hBB
  rw [gwG_locT hme heM hD hG hq he hRMT hnT U V hUV]
  exact hHB

end WalkFamilies
end CoreLean

end
