module

public import CoreLean.GX6

@[expose] public section

/-! # `lem:g-walks`: the family of `𝒵^u_□` with uniform constants

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): at the configurations small on `□̃⁹` with
`α + α₁ ≤ c` the inputs of `gwZU_family` hold: the cone conditions and the three units (`cube_inputs_adm`), the vector
unit (`clipped_cube_unitG`), and the block bound (`gwZU_HB_adm`) with the block bound `(b_𝒢, 1, ⅞δ_sf,1)` of `𝒢_□`
(`gwG_HB_adm`). The rate `θ ≤ min(⅞δ_sf,1, ⅞δ_sf,0)` and the summation at `θ/2` are hypotheses.
* `gwZU_family_U`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse SmallFieldDecay SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Classical in
/-- **The family of `𝒵^u_□`** on `𝔔_w(c_w)` for every `c_w ≤ c`, sources (`1`-forms) → sources, with the constants
`(zUConst(√N C_v, b_𝒢, c', θ), 1, θ/4)`, `b_𝒢` the number of `gwG_family_U`. -/
theorem gwZU_family_U (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c cb : ℝ, 0 < c ∧ ∃ KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ C : ℝ, 0 ≤ C ∧
      ∀ S : SeqDom, hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {θ c' : ℝ}, 0 < θ → θ ≤ 7 / 8 * dsf1 S N → θ ≤ 7 / 8 * dsf0 S →
        (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(θ / 2 * dB S y z)) ≤ c') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ), 2 ≤ RW → ∀ {cw : ℝ}, cw ≤ c →
      ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
        (∀ q, (ω q).cubes = [(q.1, 2)]) ∧
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (zUConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (gwGbE S N e m' (776 * max C 3 * S.L + 3) (WalkLocal.gwA S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb))
              (WalkLocal.gwB S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * cb)) (7 / 8 * dsf1 S N)) c' θ) 1
          (θ / 2 / 2) ω
          (fun _ => zUConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (gwGbE S N e m' (776 * max C 3 * S.L + 3) (WalkLocal.gwA S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb))
              (WalkLocal.gwB S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * cb)) (7 / 8 * dsf1 S N)) c' θ)
          (fun q => oneCubeG hD (fun q hq U => gwZU hme heM hD hG hq U) q.1) ∧
        ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
          IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
            oneCubeG hD (fun q hq U => gwZU hme heM hD hG hq U) q.1) Φ
            (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
              oneCubeG hD (fun q hq U => gwZU hme heM hD hG hq U) q Φ) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨m1, hm1, c1, hc1, KoW, CW', Koₜ, Cₜ, KoW₂, CW'₂, Koₜ₂, Cₜ₂, C, hC, hHBu⟩ :=
    gwG_HB_adm G hGc hG hN hconn h₀ hh₀
  obtain ⟨m2, hm2, c2, hc2, hInU⟩ := cube_inputs_adm G hGc hG hconn h₀ hh₀
  obtain ⟨m3, hm3, a3, ha3, hUG⟩ := clipped_cube_unitG G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨m4, hm4, c4, hc4, hZU⟩ := gwZU_HB_adm G hGc hG hconn h₀ hh₀
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = ((2 * h₀ + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = min c1 (min c2 (min c4 (min (1 / 32) (a3 / (18 * Lr ^ 2))))) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hcd]; exact lt_min hc1 (lt_min hc2 (lt_min hc4 (lt_min (by norm_num) (by positivity))))
  refine ⟨max m1 (max m2 (max m3 m4)), le_trans hm1 (le_max_left _ _), c, c1, hcpos, KoW, CW', Koₜ, Cₜ, KoW₂,
    CW'₂, Koₜ₂, Cₜ₂, C, hC, ?_⟩
  intro S hSh hM3 hRM21 hnn hML hM hR e m' hme heM he hm hRe θ c' hθ hθκ hθδ hsum ΩD hD hWD RW hRW cw hcw
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hm1' : m1 ≤ m' := le_trans (le_max_left _ _) hm
  have hm2' : m2 ≤ m' := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm3' : m3 ≤ m' :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
  have hm4' : m4 ≤ m' :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
  have hmm : 2 ≤ m' := hm1.trans hm1'
  have hc1' : c ≤ c1 := hcd ▸ min_le_left _ _
  have hc2' : c ≤ c2 := hcd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hc4' : c ≤ c4 := hcd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h32 : c ≤ 1 / 32 :=
    hcd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hca : 18 * (S.L : ℝ) ^ 2 * c ≤ a3 := by
    have h1 : c ≤ a3 / (18 * Lr ^ 2) :=
      hcd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hpos : 0 < 18 * Lr ^ 2 := by positivity
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hpow : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hL0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    calc 2 * (S.L : ℝ) ≤ 21 * (S.L : ℝ) * 1 := by linarith
      _ ≤ 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := hRM21
  have hmM : 2 ≤ S.mM := by omega
  have hA : 0 ≤ WalkLocal.gwA S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c1) := abs_nonneg _
  have hB : 0 ≤ WalkLocal.gwB S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * c1) := abs_nonneg _
  have hκ : 0 < 7 / 8 * dsf1 S N := mul_pos (by norm_num) (dsf1_pos S N)
  have hKh : (0 : ℝ) ≤ 776 * max C 3 * S.L + 3 := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have ha0 := SequenceAverages.a0_pos S
  have hbG : 0 ≤ gwGbE S N e m' (776 * max C 3 * S.L + 3) (WalkLocal.gwA S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c1))
      (WalkLocal.gwB S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * c1)) (7 / 8 * dsf1 S N) := by
    have hκ' := hκ.le
    unfold gwGbE
    positivity
  have hδ0 : 0 ≤ dsf0 S := (dsf0_pos S).le
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hCN : (0 : ℝ) ≤ 4 * N * (S.L : ℝ) ^ 4 := by positivity
  have hCv := (SFBounds.consts_nonneg S hδ0 hCs hCN (le_refl 0)).2.2
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hc' : 0 ≤ c' := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have hb := zUConst_nonneg S θ (mul_nonneg hsN hCv) hbG hc'
  refine gwZU_family hme heM hD G hG he hmm hnn hML hRM hmM RW hRW (c := c) hcw hb
    (by positivity) ?_ ?_ ?_
  · intro q hq U α α₁ hα hα₁ hac hs
    exact hInU S hSh hnn hM hR hme heM he hm2' hRe hD hq U hα hα₁ (hac.trans hc2') hs
  · intro q hq U α α₁ hα hα₁ hac hs
    obtain ⟨hCone, hKF, hKM, -⟩ := hInU S hSh hnn hM hR hme heM he hm2' hRe hD hq U hα hα₁ (hac.trans hc2') hs
    have hSmall5 : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁ :=
      (smallOn_of_smallCfg hs).mono (tcube_mono S q.1 _ (by norm_num))
    have hKG := hUG S hSL hM hR hme heM he hm3' hRe' hD Fact.out U α α₁ hα hα₁ (hac.trans h32)
      ((mul_le_mul_of_nonneg_left hac (by positivity)).trans hca) q hq hSmall5
    exact ⟨hCone, hKF, hKM, hKG⟩
  · intro q hq U α α₁ hα hα₁ hac hs
    have h := hHBu S hSh hRM21 hnn hML hM hR hme heM he hm1' hRe hD hq (cubeT_RM hme heM hD hq he)
      (cubeT_nT hme heM hD hq hmm) U hα hα₁ (hac.trans hc1') hs
    rw [gwA_cubeT (inD_of_inDdir S hM hR hD hq) hme heM, gwB_cubeT (inD_of_inDdir S hM hR hD hq) hme heM,
      dsf1_congr (S := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (S' := S) rfl N,
      gwGb_cubeT (inD_of_inDdir S hM hR hD hq) hme heM] at h
    exact hZU S hSh hM3 hRM21 hnn hM hR hme heM he hm4' hRe hD hq (cubeT_RM hme heM hD hq he)
      (cubeT_nT hme heM hD hq hmm) U hα hα₁ (hac.trans hc4') hs hbG hθ.le hθκ hθδ hc' h hsum

end WalkFamilies
end CoreLean

end
